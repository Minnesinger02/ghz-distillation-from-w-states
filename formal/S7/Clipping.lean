module

public import S7.Secants

/-! Common height paths. A finite interval of the sweep can use the
fixed upper-end spectator sums at multiplicative cost at most x/y. -/
@[expose] public section
namespace S7
open Finset Real MeasureTheory Set Filter
noncomputable section

theorem weight_scale {D E c : ℝ} (hD : 0 ≤ D) (hE : E ≤ 1/4)
    (h : D ≤ E) (hh : E ≤ c*D) : w E ≤ c*w D := by
  rcases hD.eq_or_lt with e|e
  · rw [← e,mul_zero] at hh
    rw [hh.antisymm (hD.trans h),← e,w_zero,mul_zero]
  have m := series_mono good_odds (show 0 ≤ 1-4*E by linarith)
    (show 1-4*E ≤ 1-4*D by linarith) (by linarith)
  have h0 := series_pos good_odds (show 0 ≤ 1-4*D by linarith) (by linarith)
  rw [w,w,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left m (hD.trans h)).trans (mul_le_mul_of_nonneg_right hh h0.le)

def ownRate (a s t : ℝ) := if t < a then w (t*s)/t else 0
def ownValue (a s t : ℝ) := f (min a t*s)*log 2

theorem own_rate_deriv {a s t x : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hx : t < x) (hh : min a x*s ≤ 1/4) :
    HasDerivWithinAt (ownValue a s) (ownRate a s t) (Ioi t) t ∧ 0 ≤ ownRate a s t := by
  by_cases h : t < a
  · rw [ownRate,ite_eq_left h]
    rcases hs.eq_or_lt with hz|hp
    · simp only [← hz,mul_zero,w_zero,zero_div,le_refl,and_true]
      unfold ownValue
      simpa using hasDerivWithinAt_const t (Ioi t) (0:ℝ)
    have hd : t*s ∈ Ioo (0:ℝ) (1/4) :=
      ⟨mul_pos ht hp,(mul_lt_mul_of_pos_right (lt_min h hx) hp).trans_le hh⟩
    have hw := w_mono (left_mem_Icc.mpr (by norm_num)) ⟨hd.1.le,hd.2.le⟩ hd.1.le
    rw [w_zero] at hw
    refine ⟨?_,div_nonneg hw ht.le⟩
    have he := (((f_derivative hd).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id' t).mul_const s)).mul_const (log 2)).hasDerivWithinAt (s:=Ioi t)
    rw [w_eq_entropy hd,show t*s*log 2*deriv f (t*s)/t =
      deriv f (t*s)*(1*s)*log 2 by field_simp]
    apply he.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu
      simp [ownValue,min_eq_right (le_of_lt (show u < a from hu))]
    simp [ownValue,min_eq_right h.le]
  rw [ownRate,ite_eq_right h]
  refine ⟨?_,le_rfl⟩
  apply (hasDerivWithinAt_const t (Ioi t) (ownValue a s t)).congr_of_eventuallyEq _ rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [ownValue,ownValue,min_eq_left (not_lt.mp h),min_eq_left ((not_lt.mp h).trans (le_of_lt hu))]

theorem own_integral {a s y x : ℝ} (hs : 0 ≤ s) (hy : 0 < y) (h : y ≤ x)
    (hh : min a x*s ≤ 1/4) :
    IntervalIntegrable (ownRate a s) volume y x ∧
      (∫ t in y..x, ownRate a s t) = ownValue a s x-ownValue a s y := by
  have hc : ContinuousOn (ownValue a s) (Icc y x) :=
    ((f_continuous.comp ((continuous_const.min continuous_id').mul continuous_const)).mul
      continuous_const).continuousOn
  have hd := fun t (ht : t ∈ Ioo y x) => (own_rate_deriv hs (hy.trans ht.1) ht.2 hh).1
  have hi := intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
    (fun _ ht => (own_rate_deriv hs (hy.trans ht.1) ht.2 hh).2)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr hi
  exact ⟨hi',intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h hc hd hi'⟩

variable {ι : Type} [DecidableEq ι] {P : Finset ι} {a : ι → ℝ}

def clipped (a : ι → ℝ) (x : ℝ) (i : ι) := min (a i) x

omit [DecidableEq ι] in
theorem clip_valid (ha : Valid P a) {x : ℝ} (hx : 0 ≤ x) : Valid P (clipped a x) :=
  ⟨fun j hj => le_min (ha.nn j hj) hx,
    (sum_le_sum fun j _ => min_le_left (a j) x).trans ha.norm⟩

theorem clip_bound (ha : Valid P a) {i : ι} (hi : i ∈ P) {x : ℝ} (hx : 0 ≤ x) :
    min (a i) x * pool (P.erase i) a x ≤ 1/4 := (det_domain (clip_valid ha hx) hi).2

theorem own_majorant (ha : Valid P a) {y x t c : ℝ} (hy : 0 < y)
    (hc : 1 ≤ c) (h : x ≤ c*y) (ht : t ∈ Ioo y x) :
    (∑ i ∈ P, ownRate (a i) (pool (P.erase i) a x) t) ≤ c * totalOwn P a t := by
  have ht0 := hy.trans ht.1
  have hc0 := zero_lt_one.trans_le hc
  unfold totalOwn moving
  rw [sum_div,sum_mul,mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold ownRate
  split
  next H =>
    have h1 : pool P a t = min (a i) t + pool (P.erase i) a t :=
      (add_sum_erase P (fun j => min (a j) t) hi).symm
    rw [h1,min_eq_right H.le,add_comm t,add_sub_cancel_right,one_div,← div_eq_inv_mul,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht0.le
    have hm : pool (P.erase i) a t ≤ pool (P.erase i) a x :=
      sum_le_sum fun j _ => min_le_min le_rfl ht.2.le
    have h0 : 0 ≤ pool (P.erase i) a t :=
      sum_nonneg fun j hj => le_min (ha.nn j (mem_of_mem_erase hj)) ht0.le
    refine weight_scale (mul_nonneg ht0.le h0) ?_
      (mul_le_mul_of_nonneg_left hm ht0.le) ?_
    · exact (mul_le_mul_of_nonneg_right (le_min H.le ht.2.le) (h0.trans hm)).trans
        (clip_bound ha hi (ht0.trans ht.2).le)
    rw [mul_left_comm c t]
    apply mul_le_mul_of_nonneg_left _ ht0.le
    unfold pool
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rcases le_total (a j) t with h'|h'
    · rw [min_eq_left h']
      exact (min_le_left ..).trans (le_mul_of_one_le_left (ha.nn j (mem_of_mem_erase hj)) hc)
    rw [min_eq_right h']
    exact (min_le_right ..).trans (h.trans (mul_le_mul_of_nonneg_left ht.1.le hc0.le))
  simp

end
end S7
