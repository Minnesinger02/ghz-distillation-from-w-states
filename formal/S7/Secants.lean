module

public import S7.Optimal
public import S7.Receiver

/-! A finite-difference proof of the scalar comparison for unequal
weights. It needs no endpoint derivative and permits a step across a tie. -/
@[expose] public section
namespace S7
open Set Real
noncomputable section

theorem scaled_gain {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hb : b*y ≤ 1/4) :
    f (a*y)-f (a*x) ≤ f (b*y)-f (b*x) := by
  rcases ha.eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul,sub_self]
    have hl : b*x ≤ b*y := mul_le_mul_of_nonneg_left hxy (ha.trans hab)
    exact sub_nonneg.mpr (f_mono ⟨mul_nonneg (ha.trans hab) hx,hl.trans hb⟩
      ⟨mul_nonneg (ha.trans hab) (hx.trans hxy),hb⟩ hl)
  have hb' := hp.trans_le hab
  let F := fun t => f (b*t)-f (a*t)
  have hc : Continuous F := (f_continuous.comp (continuous_const.mul continuous_id')).sub
    (f_continuous.comp (continuous_const.mul continuous_id'))
  have HD (t : ℝ) (ht : t ∈ Ioo x y) :
      HasDerivAt F ((w (b*t)-w (a*t))/(t*log 2)) t := by
    have ht0 := hx.trans_lt ht.1
    have he : b*t < 1/4 := (mul_lt_mul_of_pos_left ht.2 hb').trans_le hb
    have he' : a*t < 1/4 := (mul_le_mul_of_nonneg_right hab ht0.le).trans_lt he
    have ha' : a*t ∈ Ioo (0:ℝ) (1/4) := ⟨mul_pos hp ht0,he'⟩
    have hh : b*t ∈ Ioo (0:ℝ) (1/4) := ⟨mul_pos hb' ht0,he⟩
    have h2 := log_two_pos
    rw [w_eq_entropy ha',w_eq_entropy hh]
    have aux (u : ℝ) (hu : u*t ∈ Ioo (0:ℝ) (1/4)) :
        HasDerivAt (fun z => f (u*z)) (deriv f (u*t)*u) t := by
      simpa [Function.comp_def] using ((f_derivative hu).differentiableAt.hasDerivAt.comp t
        ((hasDerivAt_id' t).const_mul u))
    convert (aux b hh).sub (aux a ha') using 1
    field_simp
  have hm : MonotoneOn F (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (HD _ ht).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(HD t ht).deriv]
    have ht0 := hx.trans_lt ht.1
    have hl := mul_le_mul_of_nonneg_right hab ht0.le
    have hu := (mul_le_mul_of_nonneg_left ht.2.le hb'.le).trans hb
    exact div_nonneg (sub_nonneg.mpr (w_mono ⟨by positivity,hl.trans hu⟩
      ⟨by positivity,hu⟩ hl)) (mul_pos ht0 log_two_pos).le
  have H := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  unfold F at H
  linarith

theorem later_slope {a b c d : ℝ} (ha : 0 ≤ a) (hb : a < b) (hc : c < d)
    (hl : a ≤ c) (hu : b ≤ d) (hd : d ≤ 1/4) :
    (f d-f c)*(b-a) ≤ (f b-f a)*(d-c) := by
  have A : a ∈ Icc (0:ℝ) (1/4) := ⟨ha,by linarith⟩
  have B : b ∈ Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
  have C : c ∈ Icc (0:ℝ) (1/4) := ⟨by linarith,by linarith⟩
  have D : d ∈ Icc (0:ℝ) (1/4) := ⟨by linarith,hd⟩
  have h := f_concave.antitoneOn_slope_lt D ⟨A,hb.trans_le hu⟩ ⟨C,hc⟩ hl
  have h' := f_concave.antitoneOn_slope_gt A ⟨B,hb⟩ ⟨D,hb.trans_le hu⟩ hu
  rw [slope_comm _ d c,slope_comm _ d a] at h
  have h'' := h.trans h'
  simp only [slope_def_field] at h''
  exact (div_le_div_iff₀ (sub_pos.mpr hc) (sub_pos.mpr hb)).mp h''

theorem det_feasible {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ 1) :
    x*y ≤ 1/4 := by
  nlinarith [sq_nonneg (x-y),mul_self_le_mul_self (add_nonneg hx hy) hu]

theorem smaller_gain {x y s d : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hd : 0 ≤ d) (hs : y+d ≤ s) (hu : s ≤ 1) :
    f (x*(s-x))-f (x*(s-x-d)) ≤ f (y*(s-y))-f (y*(s-y-d)) := by
  have hn : 0 ≤ s-y-d := by linarith
  refine le_trans ?_ (scaled_gain hx hy hn (by linarith)
    (det_feasible (hx.trans hy) (by linarith) (by linarith)))
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rcases hd.eq_or_lt with he|he
  · simp [← he]
  have hl := later_slope (mul_nonneg hx hn)
    (mul_lt_mul_of_pos_left (show s-y-d < s-y by linarith) h)
    (mul_lt_mul_of_pos_left (show s-x-d < s-x by linarith) h)
    (mul_le_mul_of_nonneg_left (by linarith) hx)
    (mul_le_mul_of_nonneg_left (by linarith) hx)
    (det_feasible hx (by linarith) (by linarith))
  apply le_of_mul_le_mul_right _ (mul_pos h he)
  linarith only [hl]

def separate (b s x : ℝ) := f (x*(s-x)) - (b-1)/(2*b)*f (b*x^2)

theorem min_change {b s y u v : ℝ} (hb : 2 ≤ b) (hu : 0 ≤ u) (hv : u ≤ v)
    (hy : v ≤ y) (hs : b*y ≤ s) (hm : s+v ≤ 1) :
    f (y*(s+v-y))-f (y*(s+u-y)) ≤ separate b (s+v) v - separate b (s+u) u := by
  rcases hv.eq_or_lt with e|e
  · simp [e]
  have hv0 := hu.trans_lt e
  have hy0 := hv0.trans_le hy
  have hbp : 0 < b := by linarith
  have hys : y ≤ s := by nlinarith
  have hsp := hy0.trans_le hys
  have hd := det_feasible hsp.le hv0.le hm
  have hh := later_slope (mul_nonneg hsp.le hu)
    (mul_lt_mul_of_pos_left e hsp)
    (mul_lt_mul_of_pos_left (show s+u-y < s+v-y by linarith) hy0)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hys) (sub_nonneg.mpr (hv.trans hy))])
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hys) (sub_nonneg.mpr hy)])
    (det_feasible hy0.le (by linarith) (by linarith))
  have hx : s*(f (y*(s+v-y))-f (y*(s+u-y))) ≤ y*(f (s*v)-f (s*u)) := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
    linarith only [hh]
  have hn : b*(f (y*(s+v-y))-f (y*(s+u-y))) ≤ f (s*v)-f (s*u) := by
    have h0 : 0 ≤ f (s*v)-f (s*u) := sub_nonneg.mpr
      (f_mono ⟨by positivity,(mul_le_mul_of_nonneg_left hv hsp.le).trans hd⟩
        ⟨by positivity,hd⟩ (mul_le_mul_of_nonneg_left hv hsp.le))
    apply le_of_mul_le_mul_left _ hsp
    linarith only [mul_le_mul_of_nonneg_left hx hbp.le,mul_le_mul_of_nonneg_right hs h0]
  have hl := scaled_gain (mul_nonneg hbp.le hu)
    ((mul_le_mul_of_nonneg_left (hv.trans hy) hbp.le).trans hs) hu hv hd
  have hr := scaled_gain (mul_nonneg hbp.le hv0.le)
    ((mul_le_mul_of_nonneg_left hy hbp.le).trans hs) hu hv hd
  rw [show b*u*v=b*v*u by ring,show b*u*u=b*u^2 by ring] at hl
  rw [show b*v*v=b*v^2 by ring] at hr
  unfold separate
  rw [add_sub_cancel_right,add_sub_cancel_right,mul_comm v s,mul_comm u s]
  field_simp
  rw [mul_comm (u^2) b,mul_comm (v^2) b]
  linarith only [hn,mul_le_mul_of_nonneg_left (add_le_add hl hr) (show 0 ≤ b-1 by linarith)]

end
end S7
