module

public import S7.Quadratic

/-! Optimize the quadratic form in mixed input eigenbases. Pulling back
an arbitrary output optimizer gives the inequality at every 0 < t < 1. -/
@[expose] public section
namespace S7
open Real Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H G I J A B Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype Z]

omit [CompleteSpace H] in
theorem mixed_entries (a : OrthonormalBasis I ℂ H) (b : OrthonormalBasis J ℂ H)
    (v : I → J → ℂ) : ∃ T : H →L[ℂ] H, ∀ i j, ⟪b j,T (a i)⟫_ℂ = v i j := by
  let u := fun i => ∑ j, v i j • b j
  refine ⟨∑ i, rankOne ℂ (u i) (a i),fun i j => ?_⟩
  have ha : (∑ l, rankOne ℂ (u l) (a l)) (a i) = u i := by
    rw [sum_apply,sum_eq_single i]
    · simp [rankOne_apply,inner_self_eq_norm_sq_to_K,a.orthonormal.norm_eq_one]
    · intro k _ hk
      simp [rankOne_apply,a.orthonormal.inner_eq_zero hk]
    simp
  rw [ha]
  unfold u
  rw [inner_sum,sum_eq_single j]
  · simp [inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  · intro k _ hk
    simp [inner_smul_right,b.orthonormal.inner_eq_zero (Ne.symm hk)]
  simp

theorem resolvent_max (P : EigenData H I) (Q : EigenData H J)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    IsGreatest (Set.range (quadratic P Q t)) (resolvent P Q t) := by
  constructor
  · obtain ⟨T,hT⟩ := mixed_entries P.e Q.e
      (fun i j => (↑(P.p i/denom (P.p i) (Q.p j) t):ℂ)*⟪Q.e j,P.e i⟫_ℂ)
    refine ⟨T,?_⟩
    rw [quadratic_expand]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have he := resolvent_square (P.nn i) (Q.nn j) ht ⟪Q.e j,P.e i⟫_ℂ ⟪Q.e j,T (P.e i)⟫_ℂ
    simp only [hT,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    rw [hT]; exact (sub_eq_zero.mp he).symm
  rintro _ ⟨T,rfl⟩
  rw [quadratic_expand]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← sub_nonneg,resolvent_square (P.nn i) (Q.nn j) ht]
  exact mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (P.nn i))
    (mul_nonneg ht.1.le (Q.nn j))) (sq_nonneg _)

theorem resolvent_dpi (D : Channel Z H G) {P : EigenData H I} {Q : EigenData H J}
    {U : EigenData G A} {V : EigenData G B} (hp : obs U = obs P ∘ pull D)
    (hq : obs V = obs Q ∘ pull D) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    resolvent U V t ≤ resolvent P Q t := by
  obtain ⟨T,hT⟩ := (resolvent_max U V ht).1
  rw [← hT]
  refine le_trans ?_ ((resolvent_max P Q ht).2 ⟨pull D T,rfl⟩)
  unfold quadratic
  rw [hp,hq]
  refine sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])))
    (mul_le_mul_of_nonneg_left ?_ ht.1.le)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (channel_schwarz D T (P.e i)) (P.nn i)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (channel_schwarz_left D T (Q.e j)) (Q.nn j)

end
end S7
