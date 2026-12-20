module

public import S7.Chords

/-! Absolute constants for the loss of each balanced sweep. -/
@[expose] public section
namespace S7
open Set Real
noncomputable section

theorem chord_estimate {x y b t : ℝ} (hy : 0 ≤ y) (h : y < x) (hb : 0 < b)
    (hu : x*(b*x) ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    (b*(x-y)^3/(4*x))*t*(1-t) ≤ gap (phi x y) (b*y) (b*x) t ∧
      gap (phi x y) (b*y) (b*x) t ≤ 4*b*(x-y)^3/x := by
  have hx := hy.trans_lt h
  have hl := mul_le_mul_of_nonneg_left h.le hb.le
  have hp := mul_pos hb hx
  have hd := sub_pos.mpr h
  have hc : Continuous (phi x y) := by unfold phi; have := f_continuous; fun_prop
  have hq (a) : Continuous (quad a) := by unfold quad; fun_prop
  have he (z) (hz : z ∈ Ioo (b*y) (b*x)) :=
    phi_derivs hy h ((mul_nonneg hb.le hy).trans_lt hz.1)
      ((mul_lt_mul_of_pos_left hz.2 hx).trans_le hu)
  have hn (z) (hz : z ∈ Ioo (b*y) (b*x)) := (mul_nonneg hb.le hy).trans_lt hz.1
  constructor
  · let a := (x-y)/(2*(b*x))
    have h' : gap (quad a) (b*y) (b*x) t ≤ gap (phi x y) (b*y) (b*x) t := by
      refine gap_order (F':=fun z => -a*z) (G':=phiD x y) ht (hq _) hc
        (fun z hz => ⟨(quad_deriv ..).1,(he z hz).1⟩) ?_ hl
      intro z hz
      refine ⟨_,_,(quad_deriv a z).2,(he z hz).2.1,neg_le_neg ?_⟩
      exact (div_le_div_of_nonneg_left hd.le (by have := hn z hz; positivity)
        (by linarith [hz.2])).trans (he z hz).2.2.1
    rw [quad_gap] at h'
    refine le_trans (le_of_eq ?_) h'
    unfold a
    field_simp
    ring
  rcases le_total (x/2) y with hk|hk
  · let a := 2*(x-y)/(b*x)
    have h' : gap (phi x y) (b*y) (b*x) t ≤ gap (quad a) (b*y) (b*x) t := by
      refine gap_order (F':=phiD x y) (G':=fun z => -a*z) ht hc (hq _)
        (fun z hz => ⟨(he z hz).1,(quad_deriv ..).1⟩) ?_ hl
      intro z hz
      refine ⟨_,_,(he z hz).2.1,(quad_deriv a z).2,neg_le_neg ((he z hz).2.2.2.trans ?_)⟩
      unfold a
      rw [div_le_div_iff₀ (hn z hz) hp]
      have hw : b*x ≤ 2*z := by nlinarith [hz.1]
      linarith only [mul_le_mul_of_nonneg_left hw hd.le]
    refine h'.trans ?_
    rw [quad_gap,show a/2*t*(1-t)*(b*x-b*y)^2 = b*(x-y)^3/x*(t*(1-t)) by
      unfold a; field_simp]
    have hv : t*(1-t) ≤ 4 := by nlinarith [sq_nonneg (t-1/2)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
  let G := fun z => (x-y)*negMulLog z
  let H := fun z => (x-y)*(-log z - 1)
  have h' : gap (phi x y) (b*y) (b*x) t ≤ gap G (b*y) (b*x) t := by
    refine gap_order (F':=phiD x y) (G':=H) ht hc (continuous_const.mul continuous_negMulLog)
      (fun z hz => ⟨(he z hz).1,(hasDerivAt_negMulLog (hn z hz).ne').const_mul _⟩) ?_ hl
    intro z hz
    have hlog := (((Real.hasDerivAt_log (hn z hz).ne').neg).sub_const 1).const_mul (x-y)
    refine ⟨_,_,(he z hz).2.1,hlog,?_⟩
    rw [mul_neg,← div_eq_mul_inv]
    exact neg_le_neg (he z hz).2.2.2
  have hh := mul_le_mul_of_nonneg_left (log_gap (mul_nonneg hb.le hy) hl hp ht) hd.le
  have heq : gap G (b*y) (b*x) t = (x-y) * gap negMulLog (b*y) (b*x) t := by
    unfold gap G; ring
  rw [heq] at h'
  refine (h'.trans hh).trans ?_
  rw [le_div_iff₀ hx]
  have hz : x^2 ≤ 4*(x-y)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hb hd).le]

end
end S7
