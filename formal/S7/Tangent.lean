module

public import S7.Converse

/-! A linear form of the record inequality. At fixed t it survives
integration of arbitrary outcome spaces. Optimizing t restores the power. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

theorem product_tangent {k : ℕ} (hk : 0 < k) {p v B : ℝ} (hp : 0 ≤ p)
    (hv : 0 ≤ v) (hb : 0 ≤ B) (h : v^(k+1) ≤ B*p^k) {t : ℝ} (ht : 0 < t) :
    ((k:ℝ)+1)*t^k*v ≤ B + k*t^(k+1)*p := by
  rcases hp.eq_or_lt with e|hp
  · rw [← e,zero_pow hk.ne',mul_zero] at h
    have hz := (pow_nonneg hv _).antisymm' h
    rw [eq_zero_of_pow_eq_zero hz,← e,mul_zero,mul_zero,add_zero]
    exact hb
  have hu := one_add_mul_le_pow (show -2 ≤ v/(p*t)-1 by
    linarith [div_nonneg hv (mul_pos hp ht).le]) (k+1)
  rw [add_sub_cancel,div_pow] at hu
  have hh := ((le_div_iff₀ (by positivity)).mp hu).trans h
  rw [pow_succ (p*t),mul_pow] at hh
  push_cast at hh
  have he := congrArg (fun z => ((k:ℝ)+1)*p^k*t^k*z) (div_mul_cancel₀ v
    (by positivity : p*t ≠ 0))
  apply le_of_mul_le_mul_right _ (pow_pos hp k)
  rw [pow_succ]
  linarith only [hh,he]

theorem restore_power {k : ℕ} {p v B : ℝ} (hp : 0 < p) (hv : 0 ≤ v)
    (hb : 0 ≤ B) (h : ∀ t : ℝ, 0 < t → ((k:ℝ)+1)*t^k*v ≤ B + k*t^(k+1)*p) :
    p*(v/p)^(k+1) ≤ B := by
  rcases hv.eq_or_lt with hz|hv
  · simpa [← hz] using hb
  have hh := h (v/p) (by positivity)
  have he := congrArg (fun z => ((k:ℝ)+1)*(v/p)^k*z) (div_mul_cancel₀ v hp.ne')
  rw [pow_succ] at hh ⊢
  linarith only [hh,he]

end
end S7
