module

public import S7.LetterAction

/-! A label and a residual quantum system at each laboratory. The output
contains the standard GHZ vector tensored with the entire ideal residual. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {r : ℕ} {R : Receivers i r} (A : ν → Letter R)

abbrev LocalOutput (M : ℕ) := Register (ι → Fin M × Cell A)

def distributeLabels (M : ℕ) :
    Recovered (Fin M) r (Residual A) →ₗᵢ[ℂ] LocalOutput A M where
  toFun x := WithLp.toLp 2 fun z => x (z i).1 (fun j => (z (R.sites j)).1) (fun j => (z j).2)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
      ← (joinColumns (ι:=ι) (Equiv.refl (Fin M × Cell A))).sum_comp,
      Fintype.sum_prod_type]
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [← Fintype.sum_prod_type' (fun k o => ∑ t, ‖x k o t‖^2)]
    exact (labelOwners R (Fin M)).sum_comp (fun z => ∑ t, ‖x z.1 z.2 t‖^2)

def jointIdeal (M : ℕ) : LocalOutput A M :=
  WithLp.toLp 2 (fun z => target ι M (fun j => (z j).1) * letterTarget A (fun j => (z j).2))

theorem distribute_target (M : ℕ) :
    distributeLabels A M (recoveredTarget (Fin M) r (letterTarget A)) = jointIdeal A M := by
  ext z
  let p : ι → Fin M := fun j => (z j).1
  let d : ι → Cell A := fun j => (z j).2
  have eq : p = (fun _ => p i) ↔ (fun j => p (R.sites j)) = (fun _ => p i) := by
    constructor
    · intro h
      exact funext fun j => congrFun h _
    intro h
    exact (labelOwners R _).injective (Prod.ext rfl h)
  change recoveredTarget (Fin M) r (letterTarget A) (p i)
    (fun j => p (R.sites j)) d = target ι M p * letterTarget A d
  rw [target_entry p i]
  simp only [recoveredTarget,flagged,idealBlock,PiLp.smul_apply,smul_eq_mul,
    Fintype.card_fin,eq]
  split <;> simp

variable {A} {M : ℕ}
theorem word_executes {B : WordChannel A M} (h : LocalWord A B) :
    Executes 1 (serial B (asChannel (distributeLabels A M))) := by
  obtain ⟨L,hL,hB⟩ := h
  refine ⟨fun z j => packLabel (L z.1 j),.send (i:=i) ?_,?_⟩
  · constructor
    · intro x
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique]
      exact hL.1 x
    exact fun z j hj => hL.2 z.1 j hj
  intro z x
  ext s
  let p := fun j => (s j).1
  let d := fun j => (s j).2
  change B.K z.1 (tensorKet x) (p i) (fun j => p (R.sites j)) d = _
  rw [hB]
  rfl

end
end S7
