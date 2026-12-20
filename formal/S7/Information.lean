module

public import S7.Reliability

/-! The spectral variable of Section 2. Null terms are included with
zero mass, so neither a uniform spectral gap nor full rank is needed. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {W E : Type} [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n m : ℕ} (F : Flags W E n m)

def jointMass (w : W) (i : Fin n) (k : Fin m) :=
  F.p w i * ‖⟪F.v k,F.u w i⟫_ℂ‖^2

theorem mass_row (w : W) (i : Fin n) : ∑ k, jointMass F w i k = F.p w i := by
  simp [jointMass,← mul_sum,F.v.sum_sq_norm_inner_right,F.unit]

theorem mass_column (k : Fin m) :
    avg (fun w => ∑ i, jointMass F w i k) = F.q k := by
  have he (x : E) : vectorState x (rankOne ℂ (F.v k) (F.v k)) = ‖⟪F.v k,x⟫_ℂ‖^2 := by
    change (⟪rankOne ℂ (F.v k) (F.v k) x,x⟫_ℂ).re = _
    rw [rankOne_apply,inner_smul_left]
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have h := F.expansion (F.v k)
  change avg (fun w => ∑ i, F.p w i * vectorState (F.u w i)
    (rankOne ℂ (F.v k) (F.v k))) = _ at h
  simp_rw [he] at h
  rw [sum_eq_single k] at h
  · simpa [jointMass,inner_self_eq_norm_sq_to_K] using h
  · intro l _ hl
    simp [F.v.orthonormal.inner_eq_zero hl]
  simp

theorem joint_mass_nn (w : W) (i : Fin n) (k : Fin m) : 0 ≤ jointMass F w i k :=
  mul_nonneg (F.nn w i) (sq_nonneg _)

theorem mass_support (w : W) (i : Fin n) (k : Fin m) (h : 0 < jointMass F w i k) :
    0 < F.p w i ∧ 0 < F.q k := by
  have : Nonempty W := ⟨w⟩
  refine ⟨(F.nn w i).lt_of_ne (by intro e; simp [jointMass,← e] at h),?_⟩
  rw [← mass_column,avg]
  exact div_pos (sum_pos' (fun _ _ => sum_nonneg fun _ _ => joint_mass_nn _ _ _ _)
    ⟨w,mem_univ _,sum_pos' (fun _ _ => joint_mass_nn _ _ _ _) ⟨i,mem_univ _,h⟩⟩)
    (by exact_mod_cast Fintype.card_pos)

variable [Nonempty W]

theorem spectrum_total : ∑ k, F.q k = 1 := by
  simp_rw [← mass_column, sum_avg univ (fun w k => ∑ i, jointMass F w i k)]
  have h (w) : ∑ k, ∑ i, jointMass F w i k = 1 := by
    rw [sum_comm]; simp_rw [mass_row,F.norm]
  simp_rw [h,avg_const]

omit [Nonempty W] in
theorem information_mean :
    avg (fun w => ∑ i, ∑ k, jointMass F w i k * (log (F.p w i) - log (F.q k))) =
      (∑ k, negMulLog (F.q k)) - avg (fun w => ∑ i, negMulLog (F.p w i)) := by
  have h (w) : ∑ i, ∑ k, jointMass F w i k * (log (F.p w i) - log (F.q k)) =
      (∑ k, (∑ i, jointMass F w i k) * (-log (F.q k))) - ∑ i, negMulLog (F.p w i) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mass_row,negMulLog_def,neg_mul,mul_neg,sum_neg_distrib]
    rw [sum_comm (f:=fun i k => jointMass F w i k * log (F.q k))]
    simp_rw [← sum_mul]
    ring
  simp_rw [h]
  have hs (k : Fin m) : avg (fun w => (∑ i, jointMass F w i k)*(-log (F.q k))) =
      negMulLog (F.q k) := by
    rw [avg,← sum_mul,mul_div_right_comm]
    change avg (fun w => ∑ i, jointMass F w i k) * _ = _
    rw [mass_column,negMulLog_def]; ring
  rw [avg,sum_sub_distrib,sub_div]
  change avg (fun w => ∑ k, (∑ i, jointMass F w i k)*(-log (F.q k))) - _ = _
  rw [← sum_avg univ (fun w k => (∑ i, jointMass F w i k)*(-log (F.q k)))]
  simp_rw [hs]
  rfl

theorem information_exp (hu : ∀ w, Orthonormal ℂ (F.u w)) :
    avg (fun w => ∑ i, ∑ k, jointMass F w i k * exp (-(log (F.p w i) - log (F.q k)))) ≤ 1 := by
  have hq (k) : 0 ≤ F.q k := by
    rw [← mass_column,avg]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => joint_mass_nn _ _ _ _) (by positivity)
  apply avg_le_const
  intro w
  rw [sum_comm]
  refine le_trans (sum_le_sum fun k _ => ?_) (spectrum_total F).le
  have he : ∑ i, ‖⟪F.v k,F.u w i⟫_ℂ‖^2 ≤ 1 := by
    simp_rw [norm_inner_symm (F.v k)]
    simpa using (hu w).sum_inner_products_le (s:=univ) (F.v k)
  refine le_trans ?_ (mul_le_of_le_one_right (hq k) he)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases (joint_mass_nn F w i k).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (hq k) (sq_nonneg _)
  obtain ⟨hp,hq'⟩ := mass_support F w i k h
  rw [neg_sub,exp_sub,exp_log hq',exp_log hp,jointMass]
  field_simp
  exact le_of_eq (by ring)

omit [Nonempty W] in
theorem information_tail (a : ℝ) :
    lowTail F a = avg (fun w => ∑ i, ∑ k,
      if log (F.p w i)-log (F.q k) < a then jointMass F w i k else 0) := by
  unfold lowTail rejected
  congr 1
  funext w
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_ite,mul_zero]
  rcases (joint_mass_nn F w i k).eq_or_lt with h|h
  · unfold jointMass at h ⊢
    simp only [← h,ite_self]
  obtain ⟨hp,hq⟩ := mass_support F w i k h
  have he : exp (-a)*F.p w i < F.q k ↔ log (F.p w i)-log (F.q k) < a := by
    rw [← log_lt_log_iff (mul_pos (exp_pos _) hp) hq,log_mul (exp_pos _).ne' hp.ne',log_exp]
    constructor <;> intro <;> linarith
  simp only [he,jointMass]

end
end S7
