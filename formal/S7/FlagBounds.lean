module

public import S7.Step
public import S7.Concentration

/-! The single-flag bounds in Section 5, step 2. Concavity bounds
the loss by a secant starting at zero, including the final sweep. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

theorem entropy_at_det {D : ℝ} (h : 0 < D) (hu : D ≤ 1/4) :
    f D*log 2 ≤ 2*D*(1-log D) := by
  let p := smallRoot D
  have he : p*(1-p) = D := by
    unfold p smallRoot
    nlinarith only [sq_sqrt (show 0 ≤ 1-4*D by linarith)]
  have hp : 0 ≤ p := (root_mem ⟨h.le,hu⟩).1
  have hp' : p ≤ 1/2 := by simpa [one_div] using (root_mem ⟨h.le,hu⟩).2
  have h1 : D ≤ p := by nlinarith
  have h2 : p ≤ 2*D := by nlinarith
  have hq : 0 < 1-p := by linarith
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [log_inv] at ht
  have hh := mul_le_mul_of_nonneg_left ht hq.le
  rw [mul_sub,mul_inv_cancel₀ hq.ne',mul_one] at hh
  have hl := mul_le_mul_of_nonneg_left (log_le_log h h1) hp
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr
    (show log D ≤ 1 by linarith [log_le_sub_one_of_pos h]))
  change binEntropy p / log 2 * log 2 ≤ _
  rw [div_mul_cancel₀ _ log_two_pos.ne',binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  linarith only [hh,hl,h3]

theorem flag_log {x D : ℝ} (hx : 0 < x) (hu : x ≤ 1)
    (hl : x^2/16 ≤ D) : 1-log D ≤ 6*(1-log x) := by
  have h := log_le_log (by positivity) hl
  rw [log_div (by positivity) (by norm_num),log_pow,show (16:ℝ) = 2^4 by norm_num,log_pow] at h
  push_cast at h
  linarith [log_nonpos hx.le hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem flag_mean {x d A B : ℝ} (hx : 0 < x) (hu : x ≤ 1)
    (ha : 0 ≤ A) (hb : A ≤ B) (hb' : B ≤ 1/4) (hl : B = 0 ∨ x^2/16 ≤ B)
    (hd : B-A ≤ x*d) :
    (f B-f A)*log 2 ≤ 12*x*d*(1-log x) := by
  have h0 : 0 ≤ 1-log x := by linarith [log_nonpos hx.le hu]
  have hn := (sub_nonneg.mpr hb).trans hd
  rcases hl with h|h
  · have he : A = B := by linarith
    rw [he,sub_self,zero_mul,mul_assoc 12]
    positivity
  have hp : 0 < B := lt_of_lt_of_le (by positivity) h
  have hf := f_concave.2 (show B ∈ Set.Icc (0:ℝ) (1/4) from ⟨hp.le,hb'⟩)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) (1/4) by constructor <;> norm_num)
    (div_nonneg ha hp.le) (sub_nonneg.mpr ((div_le_one hp).mpr hb)) (by ring)
  simp only [smul_eq_mul,div_mul_cancel₀ _ hp.ne',mul_zero,add_zero,f_zero] at hf
  have hg := mul_le_mul_of_nonneg_left (flag_log hx hu h)
    (show 0 ≤ 2*B by positivity)
  have he := mul_le_mul_of_nonneg_left ((entropy_at_det hp hb').trans hg)
    (div_nonneg (sub_nonneg.mpr hb) hp.le)
  have hm : (B-A)/B*(2*B*(6*(1-log x))) ≤ 12*x*d*(1-log x) := by
    have ht := mul_le_mul_of_nonneg_right hd h0
    field_simp
    linarith
  have hi : (f B-A/B*f B)*log 2 = (B-A)/B*(f B*log 2) := by field_simp
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hf _) log_two_pos.le).trans
    (hi.le.trans (he.trans hm))

theorem sweep_log_sum {T : ℕ} (ht : 0 < T) :
    ∑ k ∈ range T, log ((T:ℝ)/((k:ℝ)+1)) ≤ T := by
  let g := fun k : ℕ => (k:ℝ)*log k
  have h (k : ℕ) : g (k+1)-g k ≤ log ((k:ℝ)+1)+1 := by
    rcases k.eq_zero_or_pos with h|h
    · simp [h,g]
    have h0 : 0 < (k:ℝ) := by exact_mod_cast h
    have hh := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [log_div (by positivity) h0.ne'] at hh
    have hi := mul_le_mul_of_nonneg_right hh h0.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ h0.ne'] at hi
    unfold g; push_cast; linarith
  have hh := sum_le_sum (s:=range T) fun k _ => h k
  rw [sum_range_sub,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  have he (k : ℕ) : log ((T:ℝ)/((k:ℝ)+1)) = log T - log ((k:ℝ)+1) :=
    log_div (by positivity) (by positivity)
  simp_rw [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [g,Nat.cast_zero,zero_mul] at hh
  linarith

theorem grid_weight {u r T x d : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hr : 1/2 ≤ log r) (hp : 0 < r) (ht : 0 < T) (hx : x = u^2/r)
    (hd : d ≤ 2*u/(r*T)) :
    let L := 1+log r+2*log (1/u)
    x*d*L ≤ 14*log r/(r^2*T) ∧ x*d*L^2 ≤ 98*(log r)^2/(r^2*T) := by
  intro L
  have hl : 0 ≤ L := by
    unfold L
    linarith [log_nonneg ((one_le_div hu).mpr hu')]
  have hb : u*L ≤ 7*log r := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < 1/u by positivity)) hu.le
    rw [mul_sub,mul_one_div,div_self hu.ne'] at hh
    unfold L; nlinarith
  have h0 : 0 < log r := by linarith
  have he : x*d ≤ 2*u^3/(r^2*T) := by
    rw [hx]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    field_simp
  constructor
  · refine (mul_le_mul_of_nonneg_right he hl).trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg u),
      mul_le_of_le_one_left h0.le (pow_le_one₀ hu.le hu' (n:=2))]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg L)).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hu.le hl) hb 2)
    hu.le,mul_le_of_le_one_left (sq_nonneg (log r)) hu']

end
end S7
