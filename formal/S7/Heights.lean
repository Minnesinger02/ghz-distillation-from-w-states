module
public import S7.Jensen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Height integrals for the receiver potential, in nats. -/
@[expose] public section
namespace S7
open Real MeasureTheory Set Filter Topology
noncomputable section

theorem w_mono : MonotoneOn w (Icc (0:ℝ) (1/4)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) w_continuous
  · rw [interior_Icc]
    exact fun x hx => (w_deriv hx.1 hx.2.le).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  rw [(w_deriv hx.1 hx.2.le).deriv]
  exact (series_pos good_c (by linarith [hx.2]) (by linarith [hx.1])).le

theorem kernel_ray {z A X : ℝ} (hz : 0 ≤ z) (h : (A,X) ∈ triangle z) :
    0 ≤ kernelK z A X ∧ kernelK z A X ≤ (1+z)*X*w (1/4) := by
  have hx : 0 ≤ X := h.2.1
  have ha : 0 ≤ A := h.1
  have hh : A+(1+z)*X ≤ 1 := h.2.2
  have hp : 0 < 1+z := by linarith
  have d := slab_det hz (triangle_slab h)
  constructor
  · unfold kernelK innerK
    have m := w_mono ⟨d.1,d.2.1.trans d.2.2⟩ ⟨d.1.trans d.2.1,d.2.2⟩ d.2.1
    have e := w_mono (left_mem_Icc.mpr (by norm_num)) ⟨d.1,d.2.1.trans d.2.2⟩ d.1
    rw [w_zero] at e
    exact sub_nonneg.mpr ((div_le_self e (by linarith : 1 ≤ 1+z)).trans m)
  let Y := 1/(1+z)
  have hy : 0 < Y := by unfold Y; positivity
  have ey : (1+z)*Y = 1 := by unfold Y; field_simp
  have ty : ((0:ℝ),Y) ∈ triangle z := ⟨le_rfl,hy.le,by simp [ey]⟩
  have dy := slab_det hz (triangle_slab ty)
  have fy : kernelK z 0 Y ≤ w (1/4) := by
    unfold kernelK innerK
    rw [min_eq_left hy.le] at dy ⊢
    rw [mul_zero,w_zero,zero_div,sub_zero]
    exact w_mono ⟨dy.1.trans dy.2.1,dy.2.2⟩ (right_mem_Icc.mpr (by norm_num)) dy.2.2
  have ht : (1+z)*X ∈ Icc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have H := kernelK_bound hz (A:=0) (X:=0) (by exact ⟨le_rfl,le_rfl,by simp⟩) ty ht
  have hz0 : kernelK z 0 0 = 0 := by simp [kernelK,innerK]
  have ee : (1+z)*X*Y = X := by linear_combination X*ey
  simp only [blend,mul_zero,zero_add,ee,hz0] at H
  exact (kernelK_anti hz le_rfl ha h).trans (H.trans (mul_le_mul_of_nonneg_left fy ht.1))

variable {ι : Type*}
def pool (I : Finset ι) (b : ι → ℝ) (t : ℝ) := ∑ j ∈ I, min (b j) t
def moving (I : Finset ι) (b : ι → ℝ) (t : ℝ) := ∑ j ∈ I, if t < b j then (1:ℝ) else 0
def shape (I : Finset ι) (b : ι → ℝ) (t : ℝ) := pool I b t / t - 1
def density (I : Finset ι) (b : ι → ℝ) (A s t : ℝ) :=
  moving I b t / t * kernelK (shape I b t) A (s*t)

theorem pool_cont (I : Finset ι) (b : ι → ℝ) : Continuous (pool I b) := by
  unfold pool
  exact continuous_finsetSum _ fun i _ => continuous_const.min continuous_id

theorem pool_deriv (I : Finset ι) (b : ι → ℝ) (t : ℝ) :
    HasDerivWithinAt (pool I b) (moving I b t) (Ioi t) t := by
  unfold pool moving
  apply HasDerivWithinAt.fun_sum
  intro j _
  split
  next h =>
    apply (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
      exact min_eq_right (le_of_lt hy)
    exact min_eq_right h.le
  next h =>
    apply (hasDerivWithinAt_const t (Ioi t) (b j)).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact min_eq_left ((le_of_not_gt h).trans (le_of_lt hy))
    exact min_eq_left (le_of_not_gt h)

theorem moving_nn (I : Finset ι) (b : ι → ℝ) (t : ℝ) : 0 ≤ moving I b t :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem pool_bounds {I : Finset ι} {b : ι → ℝ} (hb : ∀ j ∈ I, 0 ≤ b j)
    {t : ℝ} (ht : 0 < t) :
    0 ≤ pool I b t ∧ pool I b t ≤ ∑ j ∈ I, b j ∧
    pool I b t ≤ I.card*t ∧ (moving I b t ≠ 0 → t ≤ pool I b t) := by
  have H : ∀ j ∈ I, 0 ≤ min (b j) t := fun j hj => le_min (hb j hj) ht.le
  refine ⟨Finset.sum_nonneg H, Finset.sum_le_sum (fun _ _ => min_le_left ..), ?_, ?_⟩
  · simpa [pool] using (Finset.sum_le_sum (s:=I) (fun j _ => min_le_right (b j) t))
  intro h
  by_contra! hn
  apply h
  apply Finset.sum_eq_zero
  intro j hj
  split
  next e =>
    have h1 := Finset.single_le_sum H hj
    rw [min_eq_right e.le] at h1
    exact (hn.not_ge h1).elim
  rfl


theorem shape_domain {I : Finset ι} {b : ι → ℝ} {A s t : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A) (hs : 0 ≤ s)
    (hn : A+s*(∑ j ∈ I, b j) ≤ 1) (ht : 0 < t) (hm : moving I b t ≠ 0) :
    0 ≤ shape I b t ∧ 1+shape I b t ≤ I.card ∧
      (A,s*t) ∈ triangle (shape I b t) := by
  obtain ⟨_,h1,h2,h3⟩ := pool_bounds hb ht
  unfold shape
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ ht).mpr (by simpa using h3 hm)),
    by linarith [(div_le_iff₀ ht).mpr h2],ha,by positivity,?_⟩
  change A+(1+(pool I b t / t - 1))*(s*t) ≤ 1
  rw [show (1+(pool I b t / t - 1))*(s*t) = s*pool I b t by field_simp; ring]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h1 hs) A).trans hn

theorem density_integrable {I : Finset ι} {b : ι → ℝ} {A s T : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A) (hs : 0 ≤ s)
    (hn : A+s*(∑ j ∈ I, b j) ≤ 1) :
    IntegrableOn (density I b A s) (Ioc 0 T) := by
  have hw : Measurable w := by
    unfold w series
    apply Measurable.mul measurable_id
    apply Measurable.tsum
    intro i
    fun_prop
  have hm : Measurable (moving I b) := by
    unfold moving
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  have hz : Measurable (shape I b) := by
    unfold shape
    have h := (pool_cont I b).measurable
    fun_prop
  have hd : Measurable (density I b A s) := by
    unfold density kernelK innerK
    fun_prop
  have hi : IntegrableOn (fun _ : ℝ => (I.card:ℝ)*I.card*s*w (1/4)) (Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' hi hd.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 := ht.1
  have hw0 : 0 ≤ w (1/4) := by
    simpa using w_mono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr
      (by norm_num)) (by norm_num : (0:ℝ) ≤ 1/4)
  unfold density
  by_cases he : moving I b t = 0
  · rw [he,zero_div,zero_mul,norm_zero]; positivity
  obtain ⟨h1,h2,h3⟩ := shape_domain hb ha hs hn ht0 he
  obtain ⟨k1,k2⟩ := kernel_ray h1 h3
  have h4 := moving_nn I b t
  have h5 : moving I b t ≤ I.card := by
    have hh : ∀ j ∈ I, (if t < b j then (1:ℝ) else 0) ≤ 1 := by
      intro j _; split <;> norm_num
    simpa [moving] using Finset.sum_le_sum hh
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg h4 ht0.le) k1)]
  refine (mul_le_mul_of_nonneg_left k2 (div_nonneg h4 ht0.le)).trans ?_
  rw [show moving I b t / t * ((1+shape I b t)*(s*t)*w (1/4)) =
    moving I b t * (1+shape I b t)*s*w (1/4) by field_simp]
  gcongr


def detPath (I : Finset ι) (b : ι → ℝ) (A t : ℝ) := min A t * pool I b t
def detSpeed (I : Finset ι) (b : ι → ℝ) (A t : ℝ) :=
  (if t < A then (1:ℝ) else 0) * pool I b t + min A t * moving I b t
def speed (I : Finset ι) (b : ι → ℝ) (A t : ℝ) :=
  w (detPath I b A t) / detPath I b A t * detSpeed I b A t
def pathS (I : Finset ι) (b : ι → ℝ) (A t : ℝ) :=
  f (detPath I b A t) * log 2

theorem det_right (I : Finset ι) (b : ι → ℝ) (A t : ℝ) :
    HasDerivWithinAt (detPath I b A) (detSpeed I b A t) (Ioi t) t := by
  have H := pool_deriv ({()} : Finset Unit) (fun _ => A) t
  rw [show pool ({()} : Finset Unit) (fun _ => A) = fun v => min A v by funext; simp [pool]] at H
  simp only [moving,Finset.sum_singleton] at H
  exact H.fun_mul (pool_deriv I b t)

theorem path_right {I : Finset ι} {b : ι → ℝ} {A t : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A)
    (hn : A+(∑ j ∈ I, b j) ≤ 1) (ht : 0 < t) :
    HasDerivWithinAt (pathS I b A) (speed I b A t) (Ioi t) t ∧
    0 ≤ speed I b A t := by
  have hmin := le_min ha ht.le
  have hp := pool_bounds hb ht
  have hd : 0 ≤ detPath I b A t := mul_nonneg hmin hp.1
  have hd1 : detPath I b A t ≤ 1/4 := by
    unfold detPath
    nlinarith [hp.2.1,min_le_left A t,sq_nonneg (min A t-pool I b t),
      mul_self_le_mul_self (add_nonneg hmin hp.1)
        (show min A t + pool I b t ≤ 1 by linarith [hp.2.1,min_le_left A t])]
  have hv : 0 ≤ detSpeed I b A t := add_nonneg
    (mul_nonneg (by split <;> norm_num) hp.1) (mul_nonneg hmin (moving_nn ..))
  have hw : 0 ≤ w (detPath I b A t) := by
    simpa using w_mono (left_mem_Icc.mpr (by norm_num)) ⟨hd,hd1⟩ hd
  refine ⟨?_,mul_nonneg (div_nonneg hw hd) hv⟩
  by_cases hi : detPath I b A t ∈ Ioo (0:ℝ) (1/4)
  · have hf := f_derivative hi
    have h := (hf.comp_hasDerivWithinAt t (det_right I b A t)).mul_const (log 2)
    rw [← hf.deriv] at h
    unfold speed
    rw [w_eq_entropy hi, show detPath I b A t * log 2 * deriv f (detPath I b A t) /
      detPath I b A t * detSpeed I b A t =
      deriv f (detPath I b A t) * detSpeed I b A t * log 2 by
        have := hi.1; field_simp]
    exact h
  have hc : ∀ y : ℝ, t ≤ y → detPath I b A y = detPath I b A t := by
    intro y hy
    have hpy := pool_bounds hb (ht.trans_le hy)
    have hmy := le_min ha (ht.le.trans hy)
    rcases hd.eq_or_lt with he|he
    · rw [← he]
      unfold detPath at *
      rcases mul_eq_zero.mp he.symm with h|h
      · have hA : A = 0 := by grind
        simp [hA, min_eq_left (ht.le.trans hy)]
      have hzero : pool I b y = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.single_le_sum (f:=fun i => min (b i) t)
          (fun i hi' => le_min (hb i hi') ht.le) hj
        change min (b j) t ≤ pool I b t at hj'
        have bz : b j = 0 := by have := hb j hj; grind
        rw [bz,min_eq_left (ht.le.trans hy)]
      rw [hzero,mul_zero]
    · have eq : detPath I b A t = 1/4 := hd1.eq_or_lt.resolve_right fun hh => hi ⟨he,hh⟩
      have lo : detPath I b A t ≤ detPath I b A y :=
        mul_le_mul (min_le_min_left _ hy)
          (Finset.sum_le_sum fun j _ => min_le_min_left (b j) hy) hp.1 hmy
      apply le_antisymm _ lo
      rw [eq]
      unfold detPath
      nlinarith [sq_nonneg (min A y-pool I b y),
        mul_self_le_mul_self (add_nonneg hmy hpy.1)
          (show min A y+pool I b y ≤ 1 by linarith [hpy.2.1,min_le_left A y])]
  have hconst : HasDerivWithinAt (detPath I b A) 0 (Ioi t) t := by
    apply (hasDerivWithinAt_const t (Ioi t) (detPath I b A t)).congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hc y (le_of_lt hy)
  have he := ((det_right I b A t).derivWithin (uniqueDiffWithinAt_Ioi t)).symm.trans
    (hconst.derivWithin (uniqueDiffWithinAt_Ioi t))
  unfold speed
  rw [he,mul_zero]
  apply (hasDerivWithinAt_const t (Ioi t) (pathS I b A t)).congr_of_eventuallyEq _ rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [pathS,hc y (le_of_lt hy)]


/-- Aggregate own-coordinate entropy density at physical height t.
The second term counts all moving spectators, which have the same weight t. -/
def ownSum (I : Finset ι) (b : ι → ℝ) (A t : ℝ) :=
  (if t < A then w (t*pool I b t)/t else 0) +
  moving I b t/t * w (t*(min A t + (pool I b t - t)))

def heightJ (I : Finset ι) (b : ι → ℝ) (A : ℝ) :=
  ∫ t in (0:ℝ)..1, ownSum I b A t

def heightU (I : Finset ι) (b : ι → ℝ) (A : ℝ) :=
  heightJ I b A - f (A * ∑ j ∈ I, b j) * log 2

theorem cancel_own {I : Finset ι} {b : ι → ℝ} {A t : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ht : 0 < t) :
    ownSum I b A t = density I b A 1 t + speed I b A t := by
  have hs : shape I b t * t = pool I b t - t := by unfold shape; field_simp
  have he : 1 + shape I b t = pool I b t / t := by unfold shape; ring
  have e1 : (if t < A then w (t*pool I b t)/t else 0) =
      w (detPath I b A t) / detPath I b A t *
        ((if t < A then (1:ℝ) else 0)*pool I b t) := by
    split
    next h =>
      unfold detPath
      rw [min_eq_right h.le,one_mul]
      by_cases h0 : pool I b t = 0
      · simp [h0]
      field_simp
    simp
  have e2 : moving I b t / t * (w (detPath I b A t) / (pool I b t/t)) =
      w (detPath I b A t) / detPath I b A t * (min A t * moving I b t) := by
    by_cases hm : moving I b t = 0
    · simp [hm]
    have hp := ht.trans_le ((pool_bounds hb ht).2.2.2 hm)
    unfold detPath
    by_cases ha : min A t = 0
    · simp [ha]
    field_simp
  unfold ownSum density kernelK innerK speed detSpeed
  rw [one_mul,hs,he,div_mul_cancel₀ _ ht.ne',mul_comm (pool I b t) (min A t),
    e1, mul_sub, show min A t * pool I b t = detPath I b A t from rfl,e2]
  ring

theorem height_rep {I : Finset ι} {b : ι → ℝ} {A : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A)
    (hn : A+(∑ j ∈ I, b j) ≤ 1) :
    IntervalIntegrable (ownSum I b A) volume 0 1 ∧
    heightU I b A = ∫ t in (0:ℝ)..1, density I b A 1 t := by
  have hc : ContinuousOn (pathS I b A) (Icc 0 1) := by
    have hh := pool_cont I b
    have hf := f_continuous
    unfold pathS detPath
    exact ((hf.comp ((continuous_const.min continuous_id').mul hh)).mul
      continuous_const).continuousOn
  have hd := fun t (ht : t ∈ Ioo (0:ℝ) 1) => (path_right hb ha hn ht.1).1
  have hi := intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
    (fun t ht => (path_right hb ha hn ht.1).2)
  have hk : IntegrableOn (density I b A 1) (Ioc 0 1) :=
    density_integrable hb ha zero_le_one (by simpa)
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  have hk' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hk
  have hf := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hc hd hi'
  have hA : A ≤ 1 := by linarith [Finset.sum_nonneg hb]
  have he : pool I b 1 = ∑ j ∈ I, b j :=
    Finset.sum_congr rfl fun j hj => min_eq_left
      ((Finset.single_le_sum hb hj).trans (by linarith))
  simp only [pathS,detPath,min_eq_left hA,min_eq_right ha,he,zero_mul,f_zero,
    sub_zero] at hf
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    apply (hk.add hi).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (cancel_own hb ht.1).symm
  unfold heightU heightJ
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (g:=fun t => density I b A 1 t + speed I b A t) (fun t ht => cancel_own hb ht.1),
    intervalIntegral.integral_add hk' hi',hf]
  ring


theorem density_stop {I : Finset ι} {b : ι → ℝ} {A T : ℝ}
    (h : ∀ j ∈ I, b j ≤ T) (ht : 0 ≤ T) :
    (∫ t in (0:ℝ)..T, density I b A 1 t) =
      ∫ t : ℝ, if 0 < t then density I b A 1 t else 0 := by
  let g := fun t : ℝ => if 0 < t then density I b A 1 t else 0
  have hg : Function.support g ⊆ Ioc 0 T := by
    intro t he
    change g t ≠ 0 at he
    by_cases h0 : 0 < t
    · refine ⟨h0,le_of_not_gt fun h1 => he ?_⟩
      have hm : moving I b t = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [not_lt.mpr ((h j hj).trans h1.le)]
      simp [g,density,hm]
    exact (he (by simp [g,h0])).elim
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (μ:=volume) hg]
  exact intervalIntegral.integral_congr_Ioo_of_le ht (fun t ht' => by simp [g,ht'.1])

theorem scaled_rep {I : Finset ι} {b : ι → ℝ} {A s : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (hb' : ∀ j ∈ I, b j ≤ 1)
    (ha : 0 ≤ A) (hs : 0 ≤ s) (hn : A+s*(∑ j ∈ I, b j) ≤ 1) :
    heightU I (fun j => s*b j) A = ∫ t in Ioc (0:ℝ) 1, density I b A s t := by
  let c := fun j => s*b j
  have hc : ∀ j ∈ I, 0 ≤ c j := fun j hj => mul_nonneg hs (hb j hj)
  have hn' : A+∑ j ∈ I, c j ≤ 1 := by simpa [c,Finset.mul_sum] using hn
  have hc' : ∀ j ∈ I, c j ≤ 1 := fun _ hj =>
    (Finset.single_le_sum hc hj).trans (by linarith)
  have hc'' : ∀ j ∈ I, c j ≤ s := fun j hj => mul_le_of_le_one_right hs (hb' j hj)
  rw [(height_rep hc ha hn').2, density_stop (A:=A) hc' zero_le_one,
    ← density_stop hc'' hs, ← intervalIntegral.integral_of_le zero_le_one]
  rcases hs.eq_or_lt with he|hs'
  · rw [← he]
    simp [density,kernelK,innerK]
  have he : (∫ t in (0:ℝ)..1, s * density I c A 1 (s*t)) =
      ∫ t in (0:ℝ)..s, density I c A 1 t := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (density I c A 1) hs'.ne',
      mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ hs'.ne']
  rw [← he]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t _
  have hm : moving I c (s*t) = moving I b t := by
    simp [moving,c,mul_lt_mul_iff_right₀ hs']
  have hp : pool I c (s*t) = s*pool I b t := by
    unfold pool
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_min_of_nonneg _ _ hs).symm
  have hz : shape I c (s*t) = shape I b t := by
    unfold shape
    rw [hp,mul_div_mul_left _ _ hs'.ne']
  simp only [density,hm,hz,one_mul,← mul_assoc]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hs'.ne']

theorem potential_jensen {κ : Type*} (O : Finset κ) (p a s : κ → ℝ)
    {I : Finset ι} {b : ι → ℝ} {A : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A) (hn : A+(∑ j ∈ I, b j) ≤ 1)
    (hp : ∀ i ∈ O, 0 ≤ p i) (hp' : ∑ i ∈ O, p i = 1)
    (ha' : ∀ i ∈ O, 0 ≤ a i) (hs : ∀ i ∈ O, 0 ≤ s i)
    (hn' : ∀ i ∈ O, a i+s i*(∑ j ∈ I, b j) ≤ 1)
    (haa : ∑ i ∈ O, p i*a i ≤ A) (hss : ∑ i ∈ O, p i*s i = 1) :
    heightU I b A ≤ ∑ i ∈ O, p i * heightU I (fun j => s i*b j) (a i) := by
  have hb' : ∀ j ∈ I, b j ≤ 1 := fun _ hj =>
    (Finset.single_le_sum hb hj).trans (by linarith)
  have h1 : A+1*(∑ j ∈ I, b j) ≤ 1 := by simpa
  have h2 := density_integrable (T:=1) hb ha zero_le_one h1
  have h3 : ∀ i ∈ O, IntegrableOn (fun t => p i * density I b (a i) (s i) t)
      (Ioc (0:ℝ) 1) := fun i hi =>
    (density_integrable hb (ha' i hi) (hs i hi) (hn' i hi)).const_mul (p i)
  rw [(height_rep hb ha hn).2, intervalIntegral.integral_of_le zero_le_one]
  refine le_trans (integral_mono_ae h2 (integrable_finsetSum O h3) ?_) ?_
  swap
  · rw [integral_finsetSum O h3]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul,scaled_rep hb hb' (ha' i hi) (hs i hi) (hn' i hi)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases hm : moving I b t = 0
  · simp [density,hm]
  have H := shape_domain hb ha zero_le_one h1 ht.1 hm
  have hx : (A,t) ∈ triangle (shape I b t) := by simpa using H.2.2
  have hh := kernel_jensen O p a s A t _ H.1 hx (fun i hi =>
    (shape_domain hb (ha' i hi) (hs i hi) (hn' i hi) ht.1 hm).2.2) hp hp' haa hss
  have hw := mul_le_mul_of_nonneg_left hh (div_nonneg (moving_nn I b t) ht.1.le)
  rw [Finset.mul_sum] at hw
  simp only [density,one_mul]
  refine hw.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  ring


theorem empty_pool_U {I : Finset ι} {b : ι → ℝ} {A : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A)
    (hn : A+(∑ j ∈ I, b j) ≤ 1) (hz : ∑ j ∈ I, b j = 0) :
    heightU I b A = 0 := by
  rw [(height_rep hb ha hn).2]
  refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=(0:ℝ))
    (b:=1) (μ:=volume) (E:=ℝ))
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  have hm : moving I b t = 0 := by
    by_contra he
    have H := pool_bounds hb ht.1
    exact ht.1.not_ge ((H.2.2.2 he).trans (H.2.1.trans hz.le))
  simp [density,hm]

/-- Squared column moduli alpha and gamma and the branch probabilities
suffice. The norm remaining in the vacuum may be nonzero. -/
theorem instrument_U {κ : Type*} (O : Finset κ) (p alpha gamma : κ → ℝ)
    {I : Finset ι} {b : ι → ℝ} {A : ℝ}
    (hb : ∀ j ∈ I, 0 ≤ b j) (ha : 0 ≤ A) (hn : A+(∑ j ∈ I, b j) ≤ 1)
    (hp : ∀ i ∈ O, 0 ≤ p i) (hp' : ∑ i ∈ O, p i = 1)
    (hα : ∀ i ∈ O, 0 ≤ alpha i) (hγ : ∀ i ∈ O, 0 ≤ gamma i)
    (hbound : ∀ i ∈ O, A*gamma i + (∑ j ∈ I, b j)*alpha i ≤ p i)
    (h₁ : ∑ i ∈ O, alpha i = 1) (h₂ : ∑ i ∈ O, gamma i ≤ 1) :
    heightU I b A ≤ ∑ i ∈ O, p i *
      heightU I (fun j => alpha i / p i * b j) (A*gamma i / p i) := by
  have hs := fun i hi => div_nonneg (hα i hi) (hp i hi)
  have hx := fun i hi => div_nonneg (mul_nonneg ha (hγ i hi)) (hp i hi)
  have hh : ∀ i ∈ O, A*gamma i / p i + alpha i / p i * (∑ j ∈ I, b j) ≤ 1 := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h|h
    · simp [← h]
    rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ h,one_mul,mul_comm (alpha i)]
    exact hbound i hi
  rcases (Finset.sum_nonneg hb).eq_or_lt with hz|hz
  · rw [empty_pool_U hb ha hn hz.symm]
    apply Finset.sum_nonneg
    intro i hi
    have hc := fun j hj => mul_nonneg (hs i hi) (hb j hj)
    rw [empty_pool_U hc (hx i hi) (by rw [← Finset.mul_sum]; exact hh i hi)
      (by rw [← Finset.mul_sum,← hz,mul_zero]),mul_zero]
  have H := branch_means O p alpha gamma A _ ha hz hα hγ
    (fun i hi => by linarith [hbound i hi,mul_nonneg ha (hγ i hi)]) h₁ h₂
  exact potential_jensen O p (fun i => A*gamma i / p i) (fun i => alpha i / p i)
    hb ha hn hp hp' hx hs hh H.2 H.1

end
end S7
