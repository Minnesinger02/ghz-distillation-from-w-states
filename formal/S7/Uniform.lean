module

public import S7.Shortfall

/-! Section 5, last step. Reduce the four finite losses to the relative
shortfall with exponent 2/5, including the zero-bit regime. -/
@[expose] public section
namespace S7
open Real
noncomputable section

theorem rate_floor {r : ℝ} (h : 3 ≤ r) : log r/(2*r*log 2) ≤ rate r := by
  have hp : 0 < r := by linarith
  have hr : 0 < r-1 := by linarith
  have ht := log_two_pos
  have hu : 1/r ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : log r/r ≤ binEntropy (1/r) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    refine le_trans ?_ (le_add_of_nonneg_right (negMulLog_nonneg (sub_nonneg.mpr hu)
      (sub_le_self 1 (by positivity : 0 ≤ 1/r))))
    simp only [negMulLog_def,log_div one_ne_zero hp.ne',log_one]
    exact le_of_eq (by ring)
  have h0 := log_nonneg (show 1 ≤ r by linarith)
  unfold rate bits
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he ht.le)
    (by positivity))
  field_simp
  linarith

def sweepCount (n r : ℝ) := ⌊(n/(r^3*log n))^((1:ℝ)/5)⌋₊

def fourLosses (n r T : ℝ) :=
  n/(r*T^2)+r^2+√(r*n*T*log n)+r^2*T*log n

theorem balance_losses {n r q T : ℝ} (hr : 3 ≤ r) (hl : 1/2 ≤ log n)
    (hq : 2 ≤ q) (ht : q ≤ 2*T) (hu : T ≤ q) (he : n = q^5*r^3*log n) :
    r^2*T ≤ n ∧ fourLosses n r T ≤ 8*(n/(r*q^2)) := by
  have hp : 0 < r := by linarith
  have hq' : 0 < q := by linarith
  have ht' : 0 < T := by linarith
  have hl' : 0 < log n := by linarith
  have hn : 0 < n := by rw [he]; positivity
  have h1 : n/(r*T^2) ≤ 4*(n/(r*q^2)) := by
    field_simp
    nlinarith
  have h2 : r^2 ≤ 2*(n/(r*q^2)) := by
    nth_rw 1 [he]
    field_simp
    have hu' : 1 ≤ q^3 := one_le_pow₀ (by linarith)
    nlinarith
  have h3 : √(r*n*T*log n) ≤ n/(r*q^2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_right hu (show 0 ≤ q^4*r^3*log n by positivity)]
  have h4 : r^2*T*log n ≤ n/(r*q^2) := by
    field_simp
    have hlq := hu.trans (le_self_pow₀ (by linarith) (by decide : (3:ℕ) ≠ 0))
    linarith only [he,mul_le_mul_of_nonneg_right hlq (show 0 ≤ r^3*q^2*log n by positivity)]
  refine ⟨?_,by unfold fourLosses; linarith only [h1,h2,h3,h4]⟩
  have h5 : 2 ≤ r*q^2 := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg q)]
  have h6 := div_le_div_of_nonneg_left hn.le (by norm_num : (0:ℝ)<2) h5
  nlinarith only [h4,h6,mul_le_mul_of_nonneg_left hl (show 0 ≤ r^2*T by positivity)]

theorem uniform_deficit {n r m C : ℝ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (hm : 0 ≤ m) (hC : 1 ≤ C)
    (hloss : 32 ≤ n/(r^3*log n) →
      n*rate r - m ≤ C*log r*fourLosses n r (sweepCount n r)) :
    n*rate r*(1-16*C*(r^3*log n/n)^((2:ℝ)/5)) ≤ m ∧
    (32 ≤ n/(r^3*log n) → 2 ≤ sweepCount n r ∧ r^2*sweepCount n r ≤ n) := by
  have hn' : 0 < n := by linarith
  have hr' : 0 < r := by linarith
  have hc : 0 < C := by linarith
  have hl : 1/2 ≤ log n := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num) hn]
  have hl' : 0 < log n := by linarith
  have hlog : 0 < log r := log_pos (by linarith)
  let Q := n/(r^3*log n)
  let q := Q^((1:ℝ)/5)
  have hQ : 0 < Q := by unfold Q; positivity
  have hq : 0 < q := by unfold q; positivity
  have he : q^5 = Q := by
    unfold q
    rw [← rpow_mul_natCast hQ.le]
    norm_num
  have hinv : (r^3*log n/n)^((2:ℝ)/5) = 1/q^2 := by
    rw [show r^3*log n/n = Q⁻¹ from (inv_div _ _).symm,
      inv_rpow hQ.le,one_div]
    unfold q
    rw [← rpow_mul_natCast hQ.le]
    norm_num
  have hf : log r/(2*r) ≤ rate r := by
    apply le_trans _ (rate_floor hr)
    exact div_le_div_of_nonneg_left hlog.le (by have := log_two_pos; positivity)
      (mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]))
  rw [hinv]
  by_cases h : 32 ≤ Q
  · have hq2 : 2 ≤ q := by
      by_contra! hc'
      have hh := pow_lt_pow_left₀ hc' hq.le (by decide : (5:ℕ) ≠ 0)
      rw [he] at hh
      linarith
    let T := sweepCount n r
    have ht : 2 ≤ T := Nat.le_floor (by exact_mod_cast hq2)
    have hu : (T:ℝ) ≤ q := Nat.floor_le hq.le
    have hlq : q ≤ 2*(T:ℝ) := by
      have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
      have hh : q < (T:ℝ)+1 := Nat.lt_floor_add_one q
      linarith
    have hh := balance_losses hr hl hq2 hlq hu (by
      rw [he]; unfold Q; field_simp)
    refine ⟨?_,fun _ => ⟨ht,hh.1⟩⟩
    have h1 := (hloss h).trans (mul_le_mul_of_nonneg_left hh.2 (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hf (show 0 ≤ n*(16*C*(1/q^2)) by positivity)
    have hid : C*log r*(8*(n/(r*q^2))) = n*(16*C*(1/q^2))*(log r/(2*r)) := by
      field_simp
      ring
    rw [hid] at h1
    linarith only [h1,h2]
  have hq2 : q < 2 := by
    by_contra! hc'
    have hh := pow_le_pow_left₀ (by norm_num) hc' 5
    rw [he] at hh
    linarith
  refine ⟨le_trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hn'.le ((show 0 ≤ log r/(2*r) by positivity).trans hf)) ?_) hm,
    fun h' => False.elim (h h')⟩
  rw [sub_nonpos,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith

end
end S7
