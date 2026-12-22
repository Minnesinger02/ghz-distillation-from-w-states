module

public import S7.PhysRecursion

/-! A value attached to the physical state itself. A class can be split and
recombined without retaining a choice of triangular coordinates. Taking an
infimum avoids assuming a unique representation at rank-deficient states. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {r : ℕ} {F : Type} [Fintype F]

def physValues (φ : PhysFactor r) : Set ℝ :=
  {v | ∃ s, WRepresentable φ s ∧ v = potential univ s.a}

def physValue (φ : PhysFactor r) := sInf (physValues φ)

def outsideW (φ : PhysFactor r) : ℝ := by
  classical
  exact if ∃ s, WRepresentable φ s then 0 else 1

theorem outsideW_nonneg (φ : PhysFactor r) : 0 ≤ outsideW φ := by
  unfold outsideW
  split <;> simp

theorem outsideW_zero (φ : PhysFactor r) :
    outsideW φ = 0 ↔ ∃ s, WRepresentable φ s := by
  unfold outsideW
  split <;> simp_all

theorem physValue_le (hr : 2 ≤ r) {φ : PhysFactor r} {s : PhaseState (Fin r)}
    (hs : WRepresentable φ s) : physValue φ ≤ potential univ s.a := by
  have hr' : 2 ≤ (univ : Finset (Fin r)).card := by simpa using hr
  refine csInf_le ⟨0,?_⟩ ⟨s,hs,rfl⟩
  rintro v ⟨t,_,rfl⟩
  exact potential_nonneg hr' t.valid.nn t.valid.norm

theorem physValue_sum [DecidableEq F] (φ : F → PhysFactor r)
    (hφ : ∀ f, ∃ s, WRepresentable (φ f) s) {b : ℝ}
    (h : ∀ s : F → PhaseState (Fin r), (∀ f, WRepresentable (φ f) (s f)) →
      b ≤ ∑ f, potential univ (s f).a) :
    b ≤ ∑ f, physValue (φ f) := by
  choose s₀ hs₀ using hφ
  let cost (T : Finset F) (s : F → PhaseState (Fin r)) (f : F) :=
    if f ∈ T then physValue (φ f) else potential univ (s f).a
  have aux (T : Finset F) : ∀ s, (∀ f, WRepresentable (φ f) (s f)) →
      b ≤ ∑ f, cost T s f := by
    induction T using Finset.induction_on with
    | empty =>
      intro s hs
      simpa only [cost,notMem_empty,ite_false] using h s hs
    | @insert a T ha ih =>
      intro s hs
      rw [← add_sum_erase _ _ (mem_univ a),show cost (insert a T) s a = _ from
        ite_eq_left (mem_insert_self a T),← sub_le_iff_le_add]
      refine le_csInf ⟨_,s a,hs a,rfl⟩ ?_
      rintro y ⟨t,ht,rfl⟩
      let v := Function.update s a t
      have hv (f) : WRepresentable (φ f) (v f) := by
        by_cases hf : f = a
        · subst f; simpa [v] using ht
        simpa [v,hf] using hs f
      have hh := ih v hv
      rw [← add_sum_erase _ _ (mem_univ a)] at hh
      have he : (∑ f ∈ univ.erase a, cost T v f) =
          ∑ f ∈ univ.erase a, cost (insert a T) s f := by
        refine sum_congr rfl fun f hf => ?_
        simp [v,cost,(mem_erase.mp hf).1]
      rw [he,show cost T v a = potential univ t.a by simp [cost,v,ha]] at hh
      exact sub_le_iff_le_add.mpr hh
  simpa only [cost,mem_univ,ite_true] using aux univ s₀ hs₀

theorem outside_sum_zero (φ : F → PhysFactor r) :
    (∑ f, outsideW (φ f)) = 0 ↔ ∀ f, ∃ s, WRepresentable (φ f) s := by
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => outsideW_nonneg _)]
  simp only [mem_univ,forall_true_left,outsideW_zero]

end
end S7
