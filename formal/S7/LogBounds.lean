module

public import S7.Entropy

/-! Real logarithm certificates for the numerical comparisons. Only finite
rational sums are evaluated, with the analytic remainder retained. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000

def oddPolynomial (t : ℝ) (n : ℕ) :=
  2 * ∑ j ∈ range n, t^(2*j+1) / (2*(j:ℝ)+1)

theorem log_bracket (t x l u : ℝ) (n : ℕ) (ht : 0 ≤ t) (hu : t < 1)
    (hx : x = (1+t)/(1-t)) (h₁ : l ≤ oddPolynomial t n)
    (h₂ : oddPolynomial t n + 2*t^(2*n+1)/(1-t^2) ≤ u) :
    l ≤ log x ∧ log x ≤ u := by
  have hb := Real.sum_range_le_log_div ht hu n
  have ha := Real.log_div_le_sum_range_add ht hu n
  rw [hx]
  unfold oddPolynomial at *
  constructor <;> linarith [show 2*t^(2*n+1)/(1-t^2) =
    2*(t^(2*n+1)/(1-t^2)) by ring]

theorem log_two_bracket :
    693147180559945309/10^18 ≤ log 2 ∧ log 2 ≤ 693147180559945310/10^18 := by
  apply log_bracket (1/3) _ _ _ 20 <;> norm_num [oddPolynomial,sum_range_succ]

theorem log_three_bracket :
    1098612288668109690/10^18 ≤ log 3 ∧ log 3 ≤ 1098612288668109692/10^18 := by
  have h : 405465108108164381/10^18 ≤ log (3/2) ∧ log (3/2) ≤ 405465108108164382/10^18 := by
    apply log_bracket (1/5) _ _ _ 15 <;> norm_num [oddPolynomial,sum_range_succ]
  rw [log_div (by norm_num) (by norm_num)] at h
  constructor <;> linarith [log_two_bracket]

theorem shifted_log_bracket (t x l u : ℝ) (k n : ℕ) (ht : 0 ≤ t) (hu : t < 1)
    (hp : 0 < x) (hx : x*2^k = (1+t)/(1-t))
    (h₁ : l + k*(693147180559945310/10^18) ≤ oddPolynomial t n)
    (h₂ : oddPolynomial t n + 2*t^(2*n+1)/(1-t^2) ≤ u + k*(693147180559945309/10^18)) :
    l ≤ log x ∧ log x ≤ u := by
  have h := log_bracket _ _ _ _ _ ht hu hx h₁ h₂
  rw [log_mul hp.ne' (by positivity),log_pow] at h
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left log_two_bracket.2 (Nat.cast_nonneg k)]
  linarith only [h.2,mul_le_mul_of_nonneg_left log_two_bracket.1 (Nat.cast_nonneg k)]

theorem entropy_bracket {D p q l u l₁ u₁ l₂ u₂ l₃ u₃ l₄ u₄ : ℝ}
    (h₁ : l₁ ≤ log p ∧ log p ≤ u₁) (h₂ : l₂ ≤ log (1-p) ∧ log (1-p) ≤ u₂)
    (h₃ : l₃ ≤ log q ∧ log q ≤ u₃) (h₄ : l₄ ≤ log (1-q) ∧ log (1-q) ≤ u₄)
    (hp : 0 ≤ p) (hq : q ≤ 2⁻¹)
    (ha : 0 ≤ 1-2*p) (hb : 1-4*D ≤ (1-2*p)^2) (hc : (1-2*q)^2 ≤ 1-4*D)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (he : l*(693147180559945310/10^18) < -p*u₁-(1-p)*u₂)
    (hf : -q*l₃-(1-q)*l₄ < u*(693147180559945309/10^18)) :
    l < f D ∧ f D < u := by
  have hp' : p ≤ smallRoot D := by
    unfold smallRoot
    linarith [(Real.sqrt_le_iff.mpr ⟨ha,hb⟩)]
  have hq' : smallRoot D ≤ q := by
    unfold smallRoot
    linarith [Real.le_sqrt_of_sq_le hc]
  have h₅ : p ≤ q := hp'.trans hq'
  have h₆ := Real.binEntropy_strictMonoOn.monotoneOn
  have hm : smallRoot D ∈ Set.Icc (0:ℝ) 2⁻¹ := ⟨hp.trans hp',hq'.trans hq⟩
  have hp'' : 0 ≤ 1-p := by linarith
  have hq'' : 0 ≤ 1-q := by linarith
  unfold f bits
  constructor
  · refine (lt_div_iff₀ log_two_pos).mpr (lt_of_lt_of_le ?_ (h₆ ⟨hp,h₅.trans hq⟩ hm hp'))
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
    linarith only [he,mul_le_mul_of_nonneg_left log_two_bracket.2 hl,
      mul_le_mul_of_nonneg_left h₁.2 hp,mul_le_mul_of_nonneg_left h₂.2 hp'']
  refine (div_lt_iff₀ log_two_pos).mpr (lt_of_le_of_lt (h₆ hm ⟨hp.trans h₅,hq⟩ hq') ?_)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  linarith only [hf,mul_le_mul_of_nonneg_left log_two_bracket.1 hu,
    mul_le_mul_of_nonneg_left h₃.1 (hp.trans h₅),mul_le_mul_of_nonneg_left h₄.1 hq'']

end
end S7
