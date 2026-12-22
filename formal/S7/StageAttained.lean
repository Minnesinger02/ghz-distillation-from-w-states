module

public import S7.StageOptimum

/-! Existence of a minimizer for all the joint omniscience inequalities.
Only the sublevel through a single feasible point needs to be compact. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H)

theorem swFeasible_closed : IsClosed {x | SWFeasible S x} := by
  unfold SWFeasible
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun L => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_finsetSum L (fun i _ => continuous_apply i))

theorem sw_minimum (hr : 2 ≤ Fintype.card ι) :
    ∃ x, SWFeasible S x ∧ (∀ y, SWFeasible S y → ∑ i, x i ≤ ∑ i, y i) ∧
      swMinSum S = ∑ i, x i ∧ swOptBits S = (shannon S.P - ∑ i, x i)/log 2 := by
  obtain ⟨_,u,hu,_⟩ := swRates_nonempty S
  let f (x : ι → ℝ) := ∑ i, x i
  let K := Set.Icc (0 : ι → ℝ) (fun _ => f u) ∩ {x | SWFeasible S x}
  have hm (x) (hx : SWFeasible S x) (h : f x ≤ f u) : x ∈ K :=
    ⟨⟨fun i => sw_rate_nonneg S hr hx i,fun i =>
      (single_le_sum (s:=univ) (f:=x) (fun j _ => sw_rate_nonneg S hr hx j) (mem_univ i)).trans h⟩,hx⟩
  have hc : IsCompact K := isCompact_Icc.inter_right (swFeasible_closed S)
  have hf : Continuous f := continuous_finsetSum univ (fun i _ => continuous_apply i)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn ⟨u,hm u hu le_rfl⟩ hf.continuousOn
  have hall (y) (hy : SWFeasible S y) : f x ≤ f y := by
    rcases le_total (f y) (f u) with h|h
    · exact hmin (hm y hy h)
    exact (hmin (hm u hu le_rfl)).trans h
  have hm' : IsLeast (f '' {z | SWFeasible S z}) (f x) := by
    refine ⟨⟨x,hx.2,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hall y hy
  have he : swMinSum S = ∑ i, x i := hm'.csInf_eq
  refine ⟨x,hx.2,hall,he,?_⟩
  rw [swOptBits,swOpt_eq_shannon_sub_sInf S hr,he]

end
end S7
