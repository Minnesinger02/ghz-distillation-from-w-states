module

public import S7.Curvature

/-! Two-sided chord comparison, in nats. The logarithmic comparison
only differentiates on the open interval, including when y = 0. -/
@[expose] public section
namespace S7
open Set Real
noncomputable section

def phi (x y z : ℝ) := (f (x*z)-f (y*z))*log 2
def phiD (x y z : ℝ) := (w (x*z)-w (y*z))/z
def phiC (x y z : ℝ) := (curvB (x*z)-curvB (y*z))/z^2

theorem scaled_deriv {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) (h : a*z < 1/4) :
    HasDerivAt (fun t => f (a*t)*log 2) (w (a*z)/z) z ∧
    HasDerivAt (fun t => w (a*t)) (sh (a*z)*a) z := by
  rcases ha.eq_or_lt with e|hp
  · rw [← e]
    simp only [zero_mul,f_zero,w_zero,zero_div,mul_zero]
    exact ⟨hasDerivAt_const ..,hasDerivAt_const ..⟩
  have hd := mul_pos hp hz
  have hh := (hasDerivAt_id' z).const_mul a
  refine ⟨?_,by simpa [Function.comp_def] using (w_deriv hd h.le).comp z hh⟩
  rw [w_eq_entropy ⟨hd,h⟩]
  have he := (((f_derivative ⟨hd,h⟩).differentiableAt.hasDerivAt.comp z hh).mul_const (log 2))
  convert he using 1
  · rfl
  field_simp

theorem phi_derivs {x y z : ℝ} (hy : 0 ≤ y) (h : y < x) (hz : 0 < z)
    (hx : x*z < 1/4) :
    HasDerivAt (phi x y) (phiD x y z) z ∧ HasDerivAt (phiD x y) (-phiC x y z) z ∧
    (x-y)/(2*z) ≤ phiC x y z ∧ phiC x y z ≤ (x-y)/z := by
  have hv := mul_le_mul_of_nonneg_right h.le hz.le
  have hx' := scaled_deriv (hy.trans h.le) hz hx
  have hy' := scaled_deriv hy hz (hv.trans_lt hx)
  have hc := curv_secant (mul_nonneg hy hz.le) hv hx.le
  refine ⟨?_,?_,?_,?_⟩
  · unfold phiD
    rw [sub_div]
    unfold phi
    simpa only [sub_mul] using hx'.1.fun_sub hy'.1
  · convert (hx'.2.fun_sub hy'.2).div (hasDerivAt_id' z) hz.ne' using 1
    · rfl
    unfold phiC curvB
    ring
  · unfold phiC
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc.1 hz.le]
  unfold phiC
  rw [div_le_div_iff₀ (by positivity) hz]
  linarith only [mul_le_mul_of_nonneg_right hc.2 hz.le]

def gap (F : ℝ → ℝ) (l h t : ℝ) :=
  F ((1-t)*l+t*h) - ((1-t)*F l+t*F h)

theorem gap_order {F G F' G' : ℝ → ℝ} {l h t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : Continuous F) (hg : Continuous G)
    (h1 : ∀ z ∈ Ioo l h, HasDerivAt F (F' z) z ∧ HasDerivAt G (G' z) z)
    (h2 : ∀ z ∈ Ioo l h, ∃ p q, HasDerivAt F' p z ∧ HasDerivAt G' q z ∧ q ≤ p)
    (hl : l ≤ h) : gap F l h t ≤ gap G l h t := by
  have hd (z) (hz : z ∈ Ioo l h) :=
    (h1 z hz).1.sub (h1 z hz).2
  have hh (z) (hz : z ∈ Ioo l h) :
      ∃ d, HasDerivAt (F'-G') d z ∧ 0 ≤ d := by
    obtain ⟨p,q,hp,hq,he⟩ := h2 z hz
    exact ⟨p-q,hp.sub hq,sub_nonneg.mpr he⟩
  have hm : MonotoneOn (F'-G') (Ioo l h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo l h)
    · intro z hz; exact (hh z hz).choose_spec.1.continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun z hz => (hh z hz).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [isOpen_Ioo.interior_eq]
    intro z hz
    rw [(hh z hz).choose_spec.1.deriv]
    exact (hh z hz).choose_spec.2
  have hc : ConvexOn ℝ (Icc l h) (F-G) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc ..) (hf.sub hg).continuousOn
    · rw [interior_Icc]
      exact fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hd x hx).deriv,(hd y hy).deriv]
    exact hm hx hy hxy
  have he := hc.2 (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul,Pi.sub_apply] at he
  unfold gap; linarith

def quad (a z : ℝ) := -(a/2)*z^2

theorem quad_deriv (a z : ℝ) :
    HasDerivAt (quad a) (-a*z) z ∧ HasDerivAt (fun t => -a*t) (-a) z := by
  constructor
  · convert ((hasDerivAt_id' z).pow 2).const_mul (-(a/2)) using 1
    · rfl
    ring
  simpa using (hasDerivAt_id' z).const_mul (-a)

theorem quad_gap (a l h t : ℝ) :
    gap (quad a) l h t = (a/2)*t*(1-t)*(h-l)^2 := by unfold gap quad; ring

theorem log_gap {l h t : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hp : 0 < h)
    (ht : t ∈ Icc (0:ℝ) 1) : gap negMulLog l h t ≤ h := by
  let z := (1-t)*l+t*h
  have hz : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hl)
    (mul_nonneg ht.1 hp.le)
  have he (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ h) :
      0 ≤ negMulLog u + u*log h ∧ negMulLog u + u*log h ≤ h := by
    rcases hu.eq_or_lt with h0|h0
    · simp [← h0,hp.le]
    rw [negMulLog_def]
    have hh := Real.log_le_sub_one_of_pos (div_pos hp h0)
    rw [log_div hp.ne' h0.ne'] at hh
    constructor
    · nlinarith [log_le_log h0 hv]
    have hm := mul_le_mul_of_nonneg_left hh hu
    rw [mul_sub u (h/u),mul_div_cancel₀ _ h0.ne'] at hm
    linarith
  have hz' := (he z hz (by unfold z; nlinarith [ht.2])).2
  unfold z at hz'
  unfold gap
  linarith only [hz',mul_nonneg (sub_nonneg.mpr ht.2) (he l hl hlh).1,
    mul_nonneg ht.1 (he h hp.le le_rfl).1]

end
end S7
