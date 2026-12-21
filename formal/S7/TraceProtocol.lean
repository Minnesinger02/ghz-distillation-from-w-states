module

public import S7.Reliable
public import S7.TraceTests

/-! Proposition 10 in density-operator notation, including adaptive
outcome spaces and the paper's half trace norm convention. -/
@[expose] public section
namespace S7
open InnerProductSpace Real Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d n : ℕ}

def ghzError (A : OutSpace ι d →L[ℂ] OutSpace ι d) (h : 0 ≤ A) :=
  halfTraceNorm (A-targetTest ι d) ((IsSelfAdjoint.of_nonneg h).sub (by
    rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint,targetTest,adjoint_rankOne]))

def PreparedW (ι : Type) [Fintype ι] [DecidableEq ι] (n d : ℕ) (ε : ℝ) :=
  ∃ (A : OutSpace ι d →L[ℂ] OutSpace ι d) (h : 0 ≤ A), FromW n (trState A) ∧
    trState A 1 = 1 ∧ ghzError A h ≤ ε

theorem prepared_output [Nonempty ι] (hd : 0 < d) {ε : ℝ} (h : PreparedW ι n d ε) :
    Wprotocol ι n d ε := by
  obtain ⟨A,hA,hp,ht,he⟩ := h
  refine ⟨_,hp,ht,?_⟩
  rw [← trace_pure]
  apply (close_trace_iff _ _ ε).mpr he
  rw [targetTest,trace_pure,vector_one,ht,target_unit hd,one_pow]

theorem trace_ceiling (hr : 3 ≤ Fintype.card ι) {R : ℝ} (hR : 0 ≤ R)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, PreparedW ι n (2^⌊(n:ℝ)*R⌋₊) (e n)) :
    R ≤ cap (Fintype.card ι) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact adaptive_ceiling hr ⟨hR,e,he,hp.mono fun _ h => prepared_output (by positivity) h⟩

end
end S7
