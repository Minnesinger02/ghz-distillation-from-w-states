module

public import S7.Relative

/-! Holevo data processing, including zero input probabilities and
singular average states. Compatibility follows from the actual mean. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {H G I J A B Y Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype Y] [Fintype Z]

def vEntropy (P : EigenData H I) := ∑ i, negMulLog (P.p i)

def meanOf (p : Y → ℝ) (P : Y → EigenData H I) (Q : EigenData H J) :=
  ∀ T, obs Q T = ∑ y, p y * obs (P y) T

theorem obs_eigen (Q : EigenData H J) (j : J) :
    obs Q (rankOne ℂ (Q.e j) (Q.e j)) = Q.p j := by
  rw [obs,sum_eq_single j]
  · simp [overlap_effect,inner_self_eq_norm_sq_to_K,Q.e.orthonormal.norm_eq_one]
  · intro k _ h
    simp [overlap_effect,Q.e.orthonormal.inner_eq_zero (Ne.symm h)]
  simp

theorem relative_entropy (P : EigenData H I) (Q : EigenData H J) :
    relative P Q = -vEntropy P -
      ∑ j, obs P (rankOne ℂ (Q.e j) (Q.e j))*log (Q.p j) := by
  have he (i) : ∑ j, P.p i * ‖⟪Q.e j,P.e i⟫_ℂ‖^2*log (P.p i) =
      -(negMulLog (P.p i)) := by
    rw [← sum_mul,← mul_sum,Q.e.sum_sq_norm_inner_right,P.e.orthonormal.norm_eq_one]
    simp [negMulLog_def]
  unfold relative
  simp only [mul_sub,sum_sub_distrib,he,sum_neg_distrib,vEntropy]
  rw [sum_comm]
  simp only [obs,overlap_effect,sum_mul]

variable {p : Y → ℝ} {P : Y → EigenData H I} {Q : EigenData H J}

theorem mean_support (hp : ∀ y, 0 ≤ p y) (hm : meanOf p P Q)
    (y : Y) (hy : 0 < p y) : compatible (P y) Q := by
  intro i j hn
  let M := rankOne ℂ (Q.e j) (Q.e j)
  have hv z l : 0 ≤ (P z).p l * vectorState ((P z).e l) M := by
    rw [overlap_effect]
    exact mul_nonneg ((P z).nn l) (sq_nonneg _)
  have hi : 0 < obs (P y) M := by
    refine sum_pos' (fun l _ => hv y l) ⟨i,mem_univ _,?_⟩
    exact (hv y i).lt_of_ne (by rw [overlap_effect]; exact Ne.symm hn)
  rw [← obs_eigen Q j,hm]
  exact sum_pos' (fun z _ => mul_nonneg (hp z) (sum_nonneg fun l _ => hv z l))
    ⟨y,mem_univ _,mul_pos hy hi⟩

theorem holevo_identity (hm : meanOf p P Q) :
    (∑ y, p y * relative (P y) Q) = vEntropy Q - ∑ y, p y * vEntropy (P y) := by
  have he (j) :
      (∑ y, p y*(obs (P y) (rankOne ℂ (Q.e j) (Q.e j))*log (Q.p j))) =
        -negMulLog (Q.p j) := by
    simp_rw [← mul_assoc,← sum_mul,← hm _,obs_eigen]
    simp [negMulLog_def]
  simp only [relative_entropy,mul_sub,mul_neg,mul_sum,sum_sub_distrib,sum_neg_distrib]
  rw [sum_comm (f:=fun y j => p y*(obs (P y) (rankOne ℂ (Q.e j) (Q.e j))*log (Q.p j)))]
  simp only [he,sum_neg_distrib,vEntropy]
  ring

theorem holevo_dpi [CompleteSpace H] [CompleteSpace G] (D : Channel Z H G)
    {U : Y → EigenData G A} {V : EigenData G B} (hp : ∀ y, 0 ≤ p y)
    (hm : meanOf p P Q) (hm' : meanOf p U V)
    (h : ∀ y, obs (U y) = obs (P y) ∘ pull D) :
    vEntropy V - (∑ y, p y*vEntropy (U y)) ≤ vEntropy Q - ∑ y, p y*vEntropy (P y) := by
  have hv : obs V = obs Q ∘ pull D := by
    funext T
    rw [hm',Function.comp_apply,hm]
    simp only [h,Function.comp_apply]
  rw [← holevo_identity hm,← holevo_identity hm']
  apply sum_le_sum
  intro y _
  rcases (hp y).eq_or_lt with h0|h0
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (relative_dpi D (h y) hv
    (mean_support hp hm y h0) (mean_support hp hm' y h0)) h0.le

end
end S7
