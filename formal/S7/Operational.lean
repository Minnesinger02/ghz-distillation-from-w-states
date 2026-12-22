module

public import S7.LocalPlan
public import S7.Pooling

/-! One operational definition for both directions of the reliable-rate
interval. Every protocol is finite, is trace-preserving on all inputs,
and is implemented by local operations with k public broadcasts. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology InnerProductSpace
noncomputable section

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] {m n k p : ℕ} {ε R : ℝ}

def GHZProtocol (x : Register (ι → X)) (k m : ℕ) (ε : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (D : Channel Z (Register (ι → X)) (OutSpace ι (2^m)))
    (ρ : OutSpace ι (2^m) →L[ℂ] OutSpace ι (2^m)),
    Executes k D ∧ trState ρ = vectorState x ∘ pull D ∧
    TraceWithin ρ (rankOne ℂ (target ι (2^m)) (target ι (2^m))) ε

def ReliableRate (a : X → ι → ℝ) (R : ℝ) :=
  0 ≤ R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, GHZProtocol (blockState (repeatList a n)) k ⌊(n:ℝ)*R⌋₊ (e n)

def LOCCRate (a : ι → ℝ) (R : ℝ) :=
  0 ≤ R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, GHZProtocol (blockState (copies n a)) k ⌊(n:ℝ)*R⌋₊ (e n)

def Distillable (a : ι → ℝ) := sSup {R | LOCCRate a R}
def ListDistillable (a : X → ι → ℝ) := sSup {R | ReliableRate a R}

theorem operational_rows (hp : 0 < p) (h : GHZProtocol (inputW p n) k m ε) :
    ∃ (z : ℕ) (A : Fin z → Rows (Fin p) n (2^m)),
      basisTNI A ∧ prob A = 1 ∧ 1-ε ≤ fidelity A := by
  obtain ⟨Z,_,D,ρ,⟨L,_,hL⟩,hρ,_,ht,_,ht',hs,he⟩ := h
  let B := fun z => physicalRows (L z)
  have hA := tni_columns hL D.complete.le
  have hobs (T) : trState ρ T = ∑ z, vectorState (resultKet (B z)) T := by
    rw [hρ,Function.comp_apply,pull_vector]
    exact sum_congr rfl fun z _ => by rw [physical_ket hp (hL z)]
  have hb : prob B = 1 := by
    rw [hobs] at ht
    simpa only [prob,output_trace] using ht
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hf : 1-ε ≤ ∑ z, ghzMass (B z) := by
    have hh := (close_trace_iff hs (ht.trans ht'.symm) ε).mpr he
    rw [trace_pure] at hh
    have hx := close_target (target_unit (ι:=Fin p) (d:=2^m) (by positivity)) hh
    rw [hobs] at hx
    simpa only [output_overlap] using hx
  let e := (Fintype.equivFin Z).symm
  let A := fun z => B (e z)
  have ha : prob A = 1 := (e.sum_comp (fun z => success (B z))).trans hb
  refine ⟨_,A,fun s => ?_,ha,?_⟩
  · exact (e.sum_comp (fun z => ∏ i, ∑ j, ‖B z i j (s i)‖^2)).le.trans (hA s)
  rw [fidelity,ha,div_one]
  exact hf.trans_eq (e.sum_comp (fun z => ghzMass (B z))).symm

theorem locc_ceiling (hp : 3 ≤ p) (h : LOCCRate (initial p) R) : R ≤ cap p := by
  obtain ⟨_,e,he,hs⟩ := h
  have hh : 3 ≤ Fintype.card (Fin p) := by simpa using hp
  suffices R ≤ cap (Fintype.card (Fin p)) by simpa
  apply rate_ceiling hh
  filter_upwards [hs, he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn he'
  obtain ⟨k,hk⟩ := hn
  obtain ⟨z,A,ha,hp',hf⟩ := operational_rows (by omega : 0 < p) hk
  exact ⟨z,A,ha,hp',by linarith⟩

theorem locc_sup_ceiling (hp : 3 ≤ p) : Distillable (initial p) ≤ cap p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact Real.sSup_le (fun _ hR => locc_ceiling hp hR)
    (div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) log_two_pos.le))

end
end S7
