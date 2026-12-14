module

public import S7.Series
public import S7.Entropy
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! From the original entropy of a qubit to the analytic functions of
Section 7. The series define the smooth extension at the repeated root. -/
@[expose] public section
namespace S7
open Real Filter Set Topology
noncomputable section

def da (a : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*a (n+1)

theorem series_abs_summable {a : ℕ → ℝ} (ha : goodCoeffs a) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => a n*x^n) := by
  apply Summable.of_norm_bounded (series_summable ha (abs_nonneg x) hx)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ha n).1, abs_pow]

theorem series_deriv {a : ℕ → ℝ} (ha : goodCoeffs a) (hd : goodCoeffs (da a))
    {x : ℝ} (hx : |x| < 1) : HasDerivAt (series a) (series (da a) x) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hx
  have hr₀ : 0 ≤ r := (abs_nonneg x).trans hr.le
  have hs : x ∈ Ioo (-r) r := abs_lt.mp hr
  have h := hasDerivAt_tsum_of_isPreconnected
      (g:=fun (n : ℕ) y => a (n+1)*y^(n+1))
      (g':=fun (n : ℕ) y => da a n*y^n)
      (series_summable hd hr₀ hr') isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => by
        convert (hasDerivAt_pow (n+1) y).const_mul (a (n+1)) using 1
        simp only [da, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring)
      (fun n y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hd n).1, abs_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le n) (hd n).1.le)
      hs ((summable_nat_add_iff 1).mpr (series_abs_summable ha hx)) hs
  apply (h.const_add (a 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
  have hy' : |y| < 1 := lt_trans (abs_lt.mpr hy) hr'
  unfold series
  rw [(series_abs_summable ha hy').tsum_eq_zero_add, pow_zero, mul_one]

def oddsCoeff (n : ℕ) := 2 / (2*(n:ℝ)+1)

theorem good_odds : goodCoeffs oddsCoeff := by
  intro n
  unfold oddsCoeff
  constructor
  · positivity
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem good_odds_deriv : goodCoeffs (da oddsCoeff) := by
  intro n
  unfold da oddsCoeff
  push_cast
  constructor
  · positivity
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem da_c : da c = gc := by
  ext n
  unfold da c gc b
  push_cast
  field_simp
  ring

theorem odds_series_relation {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    series oddsCoeff v + v*series (da oddsCoeff) v =
    series c v + series (da oddsCoeff) v := by
  have sa := series_summable good_odds hv hv'
  have sd := series_summable good_odds_deriv hv hv'
  have sc := series_summable good_c hv hv'
  unfold series
  conv_lhs => rw [sa.tsum_eq_zero_add, ← tsum_mul_left, add_assoc]
  conv_rhs => rw [← sc.tsum_add sd, (sc.add sd).tsum_eq_zero_add]
  congr 1
  · norm_num [oddsCoeff,c,da]
  rw [← ((summable_nat_add_iff 1).mpr sa).tsum_add (sd.mul_left v)]
  refine tsum_congr fun n => ?_
  unfold da oddsCoeff c
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- Smooth power-series representative of D log(2) f'(D) in the interior.
At D=0 multiplication by zero gives the required continuous value. -/
def w (D : ℝ) := D*series oddsCoeff (1-4*D)

@[simp] theorem w_zero : w 0 = 0 := by simp [w]

theorem w_eq_entropy {D : ℝ} (h : D ∈ Ioo (0:ℝ) (1/4)) :
    w D = D*log 2*deriv f D := by
  have hs := s_mem h
  have hx : |√(1-4*D)| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
  have he : odds (√(1-4*D)) = series oddsCoeff (1-4*D) * √(1-4*D) := by
    unfold odds series
    rw [← (Real.hasSum_log_sub_log_of_abs_lt_one hx).tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [pow_succ, pow_mul, Real.sq_sqrt (by linarith [h.2] : 0 ≤ 1-4*D)]
    unfold oddsCoeff
    ring
  unfold w
  rw [(f_derivative h).deriv, slope_def_field, he, show odds 0 = 0 by simp [odds],
    sub_zero, sub_zero]
  rw [mul_div_cancel_right₀ _ hs.1.ne']
  have := log_two_pos
  field_simp

theorem w_deriv {D : ℝ} (hD : 0 < D) (hD' : D ≤ 1/4) :
    HasDerivAt w (sh D) D := by
  have hv : 0 ≤ 1-4*D := by linarith
  have hv' : 1-4*D < 1 := by linarith
  have hx : |1-4*D| < 1 := by rwa [abs_of_nonneg hv]
  have hy : HasDerivAt (fun t : ℝ => 1-4*t) (-4) D := by
    simpa using ((hasDerivAt_id' D).const_mul 4).const_sub 1
  have h := (series_deriv good_odds good_odds_deriv hx).comp D hy
  convert (hasDerivAt_id' D).mul h using 1
  · rfl
  unfold sh
  simp only [Function.comp_apply]
  linarith [odds_series_relation hv hv']

theorem sh_deriv {D : ℝ} (hD : 0 < D) (hD' : D ≤ 1/4) :
    HasDerivAt sh (-sg D) D := by
  have hv : 0 ≤ 1-4*D := by linarith
  have hx : |1-4*D| < 1 := by rw [abs_of_nonneg hv]; linarith
  have hy : HasDerivAt (fun t : ℝ => 1-4*t) (-4) D := by
    simpa using ((hasDerivAt_id' D).const_mul 4).const_sub 1
  convert (series_deriv good_c (by rw [da_c]; exact good_gc) hx).comp D hy using 1
  · rfl
  unfold sg
  rw [da_c]
  ring

end
end S7
