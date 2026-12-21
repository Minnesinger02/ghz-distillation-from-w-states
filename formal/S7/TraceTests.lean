module

public import S7.Target
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Operational trace distance in finite dimension. For a normalized
pair, a binary test bound is equivalent to half the sum of the absolute
eigenvalues of the Hermitian difference. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]

def trState (A : H →L[ℂ] H) : QState H :=
  fun T => (LinearMap.trace ℂ H (T.toLinearMap * A.toLinearMap)).re

theorem trState_sub (A B : H →L[ℂ] H) (T : H →L[ℂ] H) :
    trState (A-B) T = trState A T - trState B T := by
  unfold trState
  change (LinearMap.trace ℂ H (T.toLinearMap * (A.toLinearMap-B.toLinearMap))).re = _
  rw [mul_sub,map_sub,Complex.sub_re]

theorem trace_diagonal (A : H →L[ℂ] H) (e : OrthonormalBasis J ℂ H) (p : J → ℝ)
    (he : ∀ i, A (e i) = (p i : ℂ) • e i) (T : H →L[ℂ] H) :
    trState A T = ∑ i, p i*vectorState (e i) T := by
  rw [trState,LinearMap.trace_eq_sum_inner _ e,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (⟪e i,T (A (e i))⟫_ℂ).re = p i*(⟪T (e i),e i⟫_ℂ).re
  rw [he,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (p i * ·) (inner_re_symm (𝕜:=ℂ) (e i) (T (e i)))

theorem trace_pure [FiniteDimensional ℂ H] (x : H) :
    trState (rankOne ℂ x x) = vectorState x := by
  funext T
  have he : T.toLinearMap * (rankOne ℂ x x).toLinearMap =
      (rankOne ℂ (T x) x).toLinearMap := by
    ext v
    change T (rankOne ℂ x x v) = rankOne ℂ (T x) x v
    rw [rankOne_apply,map_smul,rankOne_apply]
  rw [trState,he,trace_rankOne]
  exact inner_re_symm (𝕜:=ℂ) x (T x)

variable [CompleteSpace H]

theorem basis_test (e : OrthonormalBasis J ℂ H) (p : J → ℝ) :
    ∃ T : H →L[ℂ] H, 0 ≤ T ∧ T ≤ 1 ∧ ∀ i, vectorState (e i) T =
      if 0 ≤ p i then 1 else 0 := by
  classical
  let S := univ.filter (fun i => 0 ≤ p i)
  let P := fun i => rankOne ℂ (e i) (e i)
  have hp (i) : 0 ≤ P i :=
    (isStarProjection_rankOne_self (𝕜:=ℂ) (e.orthonormal.norm_eq_one i)).nonneg
  have ha : ∑ i, P i = 1 := by
    ext v
    rw [sum_apply]
    simp only [P,rankOne_apply,← e.repr_apply_apply]
    exact e.sum_repr v
  refine ⟨∑ i ∈ S, P i,sum_nonneg fun i _ => hp i,
    (sum_le_univ_sum_of_nonneg hp).trans_eq ha,fun i => ?_⟩
  have he (j) : vectorState (e i) (P j) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      rw [overlap_effect,inner_self_eq_norm_sq_to_K,e.orthonormal.norm_eq_one]; simp
    simp [P,overlap_effect,h,e.orthonormal.inner_eq_zero (Ne.symm h)]
  rw [map_sum]
  simp only [he,sum_ite_eq,S,mem_filter,mem_univ,true_and]

theorem close_spectral {ρ σ : QState H} (e : OrthonormalBasis J ℂ H) (p : J → ℝ)
    (he : ∀ T, ρ T-σ T = ∑ i, p i*vectorState (e i) T) (hn : ρ 1 = σ 1) (ε : ℝ) :
    Close ρ σ ε ↔ (∑ i, |p i|)/2 ≤ ε := by
  have hs := he 1
  simp only [hn,sub_self,vector_one,e.orthonormal.norm_eq_one,one_pow,mul_one] at hs
  have htest (T : H →L[ℂ] H) : 2*(ρ T-σ T) = ∑ i, p i*(2*vectorState (e i) T-1) := by
    simp only [he,mul_sub,mul_one,sum_sub_distrib,← hs,sub_zero,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  constructor
  · intro h
    obtain ⟨T,h0,h1,hv⟩ := basis_test e p
    have hx (i) : p i*(2*vectorState (e i) T-1) = |p i| := by
      rw [hv]
      split
      next h => rw [abs_of_nonneg h]; ring
      next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hh := htest T
    simp_rw [hx] at hh
    linarith [(abs_le.mp (h T h0 h1)).2]
  intro h T h0 h1
  have hv (i) : |p i*(2*vectorState (e i) T-1)| ≤ |p i| := by
    have ha := vector_mono (e i) h0
    have hb := vector_mono (e i) h1
    rw [map_zero] at ha
    rw [vector_one,e.orthonormal.norm_eq_one,one_pow] at hb
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hv i)
  rw [← htest,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

variable [FiniteDimensional ℂ H]

def halfTraceNorm (A : H →L[ℂ] H) (h : IsSelfAdjoint A) :=
  (∑ i, |h.isSymmetric.eigenvalues rfl i|)/2

theorem close_trace_iff {A B : H →L[ℂ] H} (h : IsSelfAdjoint (A-B))
    (hn : trState A 1 = trState B 1) (ε : ℝ) :
    Close (trState A) (trState B) ε ↔ halfTraceNorm (A-B) h ≤ ε := by
  have hs := h.isSymmetric
  refine close_spectral (hs.eigenvectorBasis rfl) (hs.eigenvalues rfl) ?_ hn ε
  intro T
  rw [← trState_sub]
  exact trace_diagonal _ _ _ (hs.apply_eigenvectorBasis rfl) T

end
end S7
