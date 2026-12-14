module

public import S7.Weight

/-! Closed domain of the inner kernel and the two derivatives of the
raw expression on affine lines. The truncation by min is handled later. -/
@[expose] public section
namespace S7
open Real Filter Set Topology
noncomputable section

theorem w_continuous : ContinuousOn w (Icc (0:ℝ) (1/4)) := by
  intro D hD
  rcases hD.1.eq_or_lt with h | h
  · subst D
    change Tendsto w _ (𝓝 (w 0))
    rw [w_zero]
    have H : Tendsto (fun x => f x * log 2) (𝓝[Icc (0:ℝ) (1/4)] 0) (𝓝 0) := by
      simpa using ((f_continuous.continuousWithinAt
        (x:=0) (s:=Icc (0:ℝ) (1/4))).tendsto.mul_const (log 2))
    apply squeeze_zero' _ _ H
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx.1.eq_or_lt with h | h
      · subst x; simp
      unfold w
      exact mul_nonneg h.le (series_pos good_odds (by linarith [hx.2]) (by linarith)).le
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x hx hx'
      rcases hx.1.eq_or_lt with h | h
      · subst x; simp
      have hi : x ∈ Ioo (0:ℝ) (1/4) := ⟨h,hx'⟩
      have sl := f_concave.deriv_le_slope (left_mem_Icc.mpr (by norm_num)) hx h
        (f_derivative hi).differentiableAt
      rw [slope_def_field, f_zero, sub_zero, sub_zero, le_div_iff₀ h] at sl
      rw [w_eq_entropy hi]
      nlinarith [mul_le_mul_of_nonneg_right sl log_two_pos.le]
  · exact (w_deriv h hD.2).continuousAt.continuousWithinAt

def slab (z A X : ℝ) : Prop := 0 ≤ A ∧ A ≤ X ∧ A+(1+z)*X ≤ 1

def innerK (z A X : ℝ) : ℝ :=
  w (X*(A+z*X)) - w ((1+z)*X*A)/(1+z)

def kernelK (z A X : ℝ) := innerK z (min A X) X

theorem slab_det {z A X : ℝ} (hz : 0 ≤ z) (h : slab z A X) :
    0 ≤ (1+z)*X*A ∧ (1+z)*X*A ≤ X*(A+z*X) ∧ X*(A+z*X) ≤ 1/4 := by
  have ha := h.1
  have hx := ha.trans h.2.1
  refine ⟨by positivity, ?_, ?_⟩
  · nlinarith [show 0 ≤ z*X*(X-A) from
      mul_nonneg (mul_nonneg hz hx) (sub_nonneg.mpr h.2.1)]
  · nlinarith [sq_nonneg (X-1/2), mul_le_mul_of_nonneg_left h.2.2 hx]

/-- Composition continuous up to the singular boundary. -/
theorem innerK_limit {ι : Type*} {l : Filter ι} {a x : ι → ℝ} {A X z : ℝ}
    (hz : 0 ≤ z) (h : slab z A X) (ht : ∀ᶠ t in l, slab z (a t) (x t))
    (ha : Tendsto a l (𝓝 A)) (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun t => innerK z (a t) (x t)) l (𝓝 (innerK z A X)) := by
  obtain ⟨h₁,h₂,h₃⟩ := slab_det hz h
  have hd := w_continuous _ (show X*(A+z*X) ∈ Icc (0:ℝ) (1/4) from ⟨h₁.trans h₂,h₃⟩)
  have he := w_continuous _ (show (1+z)*X*A ∈ Icc (0:ℝ) (1/4) from ⟨h₁,h₂.trans h₃⟩)
  have dd : Tendsto (fun t => x t*(a t+z*x t)) l (𝓝[Icc (0:ℝ) (1/4)] (X*(A+z*X))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(hx.mul (ha.add (hx.const_mul z))), ?_⟩
    filter_upwards [ht] with t ht'
    obtain ⟨d,e,f⟩ := slab_det hz ht'
    exact ⟨d.trans e,f⟩
  have ee : Tendsto (fun t => (1+z)*x t*a t) l (𝓝[Icc (0:ℝ) (1/4)] ((1+z)*X*A)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨((hx.const_mul (1+z)).mul ha), ?_⟩
    filter_upwards [ht] with t ht'
    obtain ⟨d,e,f⟩ := slab_det hz ht'
    exact ⟨d,e.trans f⟩
  exact (hd.tendsto.comp dd).sub ((he.tendsto.comp ee).div_const (1+z))

def dInnerK (z p q A X : ℝ) :=
  sh (X*(A+z*X))*(X*p+(A+2*z*X)*q) - sh ((1+z)*X*A)*(X*p+A*q)

theorem innerK_derivative {t z p q : ℝ} {a x : ℝ → ℝ}
    (hz : 0 ≤ z) (h : slab z (a t) (x t)) (ha₀ : 0 < a t)
    (ha : HasDerivAt a p t) (hx : HasDerivAt x q t) :
    HasDerivAt (fun s => innerK z (a s) (x s)) (dInnerK z p q (a t) (x t)) t := by
  obtain ⟨_,h₂,h₃⟩ := slab_det hz h
  have hxt := lt_of_lt_of_le ha₀ h.2.1
  have he : 0 < (1+z)*x t*a t := by positivity
  have hd := lt_of_lt_of_le he h₂
  have d := hx.mul (ha.add (hx.const_mul z))
  have e := (hx.const_mul (1+z)).mul ha
  convert ((w_deriv hd h₃).comp t d).sub
      (((w_deriv he (h₂.trans h₃)).comp t e).div_const (1+z)) using 1
  · rfl
  unfold dInnerK
  simp only [Pi.add_apply]
  field_simp
  ring

theorem dInnerK_nonneg {t z p q : ℝ} {a x : ℝ → ℝ}
    (hz : 0 < z) (h : slab z (a t) (x t)) (ha₀ : 0 < a t) (ha' : a t < x t)
    (ha : HasDerivAt a p t) (hx : HasDerivAt x q t) :
    ∃ d : ℝ, HasDerivAt (fun s => dInnerK z p q (a s) (x s)) d t ∧ 0 ≤ d := by
  obtain ⟨_,h₂,h₃⟩ := slab_det hz.le h
  have hxt := lt_trans ha₀ ha'
  have he : 0 < (1+z)*x t*a t := by positivity
  have hd := lt_of_lt_of_le he h₂
  have d := hx.mul (ha.add (hx.const_mul z))
  have e := (hx.const_mul (1+z)).mul ha
  have k := (((sh_deriv hd h₃).comp t d).mul
      ((hx.mul_const p).add ((ha.add (hx.const_mul (2*z))).mul_const q))).sub
      (((sh_deriv he (h₂.trans h₃)).comp t e).mul
      ((hx.mul_const p).add (ha.mul_const q)))
  refine ⟨_, k, ?_⟩
  have psd := series_hessian_psd hxt hz (div_pos ha₀ hxt)
    ((div_lt_one hxt).mpr ha')
    (D:=x t*(a t+z*x t)) (E:=(1+z)*x t*a t) (by field_simp)
    (by field_simp) h₃ p q
  simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply] at *
  apply le_trans psd
  exact le_of_eq (by field_simp; ring)

end
end S7
