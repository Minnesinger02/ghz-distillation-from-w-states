module

public import S7.SeriesFinite
public import S7.Hessian
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Convergence, the scalar inequality (35), and its application to the
interior Hessian. Here h, g and F are defined directly by (36). -/
@[expose] public section
namespace S7
open Finset Filter Topology
noncomputable section

def series (a : ℕ → ℝ) (u : ℝ) : ℝ := ∑' n : ℕ, a n*u^n

def goodCoeffs (a : ℕ → ℝ) := ∀ n, 0 < a n ∧ a n ≤ 2

theorem good_b : goodCoeffs b := by
  intro n
  refine ⟨b_pos n,?_⟩
  unfold b
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem good_c : goodCoeffs c := by
  intro n
  unfold c
  constructor
  · positivity
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem good_gc : goodCoeffs gc := by
  intro n
  unfold gc b
  constructor
  · positivity
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem series_summable {a : ℕ → ℝ} (ha : goodCoeffs a) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    Summable (fun n : ℕ => a n*u^n) := by
  apply Summable.of_nonneg_of_le _ _ ((summable_geometric_of_lt_one hu hu').mul_left 2)
  · exact fun n => mul_nonneg (ha n).1.le (pow_nonneg hu n)
  · exact fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hu n)

theorem series_pos {a : ℕ → ℝ} (ha : goodCoeffs a) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    0 < series a u := by
  have h := series_summable ha hu hu'
  unfold series
  rw [h.tsum_eq_zero_add, pow_zero, mul_one]
  exact add_pos_of_pos_of_nonneg (ha 0).1
    (tsum_nonneg fun n => mul_nonneg (ha _).1.le (pow_nonneg hu _))

theorem series_mono {a : ℕ → ℝ} (ha : goodCoeffs a) {u v : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ u) (hu' : u < 1) :
    series a v ≤ series a u :=
  (series_summable ha hv (lt_of_le_of_lt hu hu')).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu n) (ha n).1.le)
    (series_summable ha (le_trans hv hu) hu')

theorem trunc_tendsto {a : ℕ → ℝ} (ha : goodCoeffs a) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    Tendsto (trunc a u) atTop (𝓝 (series a u)) :=
  (series_summable ha hu hu').hasSum.tendsto_sum_nat

theorem series_bound {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hu' : u < 1) :
    (series c u - series c v)*(series b u - series b v) ≤
    (u-v)*(2*(series gc u * series b v - series gc v * series b u)) := by
  have hv' : v < 1 := lt_of_le_of_lt hu hu'
  have hu₀ : 0 ≤ u := le_trans hv hu
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hs := tendsto_add_atTop_nat 1
  have cu := trunc_tendsto good_c hu₀ hu'
  have cv := trunc_tendsto good_c hv hv'
  have bu := trunc_tendsto good_b hu₀ hu'
  have bv := trunc_tendsto good_b hv hv'
  have gu := trunc_tendsto good_gc hu₀ hu'
  have gv := trunc_tendsto good_gc hv hv'
  exact le_of_tendsto_of_tendsto' (((cu.sub cv).comp hs).mul ((bu.sub bv).comp hs))
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (((gu.mul bv).sub (gv.mul bu)).comp ht))) (trunc_bound hv hu)

/-- The normalization relating the power series of h, F and g at zero. -/
theorem coeff_zero : c 0 = b 0 + 2*gc 0 := by norm_num [gc,b,c]

theorem coeff_recurrence (n : ℕ) :
    c (n+1) = b (n+1) + 2*gc (n+1) - 2*gc n := by
  unfold gc c b
  push_cast
  field_simp
  ring

/-- F=h-2Dg in the power-series coordinates u=1-4D, g=4 times series gc. -/
theorem series_relation {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    series b u = series c u - 2*(1-u)*series gc u := by
  have sc := series_summable good_c hu hu'
  have sb := series_summable good_b hu hu'
  have sg := series_summable good_gc hu hu'
  have h : series c u + 2*u*series gc u = series b u + 2*series gc u := by
    unfold series
    conv_lhs => rw [sc.tsum_eq_zero_add, ← tsum_mul_left, add_assoc]
    conv_rhs => rw [← tsum_mul_left, ← sb.tsum_add (sg.mul_left 2)]
    rw [(sb.add (sg.mul_left 2)).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, coeff_zero]
    congr 1
    rw [← ((summable_nat_add_iff 1).mpr sc).tsum_add (sg.mul_left (2*u))]
    refine tsum_congr fun n => ?_
    rw [coeff_recurrence, pow_succ]
    ring
  linarith

def sh (D : ℝ) := series c (1-4*D)
def sg (D : ℝ) := 4*series gc (1-4*D)
def sF (D : ℝ) := series b (1-4*D)

theorem sF_relation {D : ℝ} (hD : 0 < D) (hD' : D ≤ 1/4) :
    sF D = sh D - 2*D*sg D := by
  unfold sF sh sg
  rw [series_relation (by linarith : 0 ≤ 1-4*D) (by linarith)]
  ring

theorem scalar_inequality {D E : ℝ} (hE : 0 < E) (h : E ≤ D) (hD : D ≤ 1/4) :
    (sh E - sh D)*(sF E - sF D) ≤ 2*(D-E)*(sg E*sF D-sg D*sF E) := by
  unfold sh sF sg
  apply le_trans (series_bound (by linarith : 0 ≤ 1-4*D)
    (by linarith : 1-4*D ≤ 1-4*E) (by linarith))
  exact le_of_eq (by ring)

/-- The interior second variation is nonnegative for the series in (36).
No scalar inequality or sign conditions on the functions are assumed. -/
theorem series_hessian_psd {X y z D E : ℝ}
    (hx : 0 < X) (hz : 0 < z) (hy : 0 < y) (hy' : y < 1)
    (h₁ : D = (y+z)*X^2) (h₂ : E = (1+z)*y*X^2) (hD : D ≤ 1/4)
    (p q : ℝ) :
    0 ≤ X^2*((1+z)*sg E*(p+y*q)^2-sg D*(p+(y+2*z)*q)^2)
        - 2*(sh E-sh D)*p*q + 2*z*sh D*q^2 := by
  have hE : 0 < E := by rw [h₂]; positivity
  have h : E ≤ D := by
    rw [← sub_nonneg, h₁,h₂]
    convert mul_nonneg (show 0 ≤ z*X^2 by positivity) (sub_nonneg.mpr hy'.le) using 1
    ring
  have hD₀ : 0 < D := lt_of_lt_of_le hE h
  have hv : 0 ≤ 1-4*D := by linarith
  have hu : 1-4*D ≤ 1-4*E := by linarith
  have hu' : 1-4*E < 1 := by linarith
  apply hessian_psd hx hz hy hy' h₁ h₂ (sF_relation hD₀ hD)
    (sF_relation hE (le_trans h hD)) (series_mono good_c hv hu hu') _ _
    (series_mono good_b hv hu hu') (series_pos good_b hv (by linarith))
    (scalar_inequality hE h hD)
  · exact mul_le_mul_of_nonneg_left (series_mono good_gc hv hu hu') (by norm_num)
  · exact mul_pos (by norm_num) (series_pos good_gc (le_trans hv hu) hu')

end
end S7
