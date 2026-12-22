module

public import S7.Entropy

/-! At equal weights, the minimum receiver loss as a fraction of the total entropy lost in one small step. The rate proof itself uses secants. -/
@[expose] public section
namespace S7
open Real Set Filter Topology
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000


def entropyDrop (D a δ : ℝ) := f D - f (D-a*δ)

theorem entropy_share {b x : ℝ} (hb : 2 ≤ b) (hx : 0 < x) (hw : (b+1)*x ≤ 1) :
    let D := b*x^2
    Tendsto (fun δ => entropyDrop D x δ /
        (entropyDrop D (b*x) δ + b * entropyDrop D x δ)) (𝓝[>] 0) (𝓝 (1/(2*b))) := by
  intro D
  have hb' : 0 < b := by linarith
  have hd : D ∈ Ioo (0:ℝ) (1/4) := by
    refine ⟨by unfold D; positivity,?_⟩
    have hs : ((b+1)*x)^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) hw 2
    have hl : 0 < ((b-1)*x)^2 := sq_pos_of_pos (mul_pos (by linarith) hx)
    unfold D
    nlinarith
  let c := slope odds 0 (√(1-4*D)) / log 2
  have hc : 0 < c := by
    have hs := s_mem hd
    have hp := hs.1
    have hu := hs.2
    unfold c
    apply div_pos _ log_two_pos
    rw [slope_def_field,sub_zero]
    apply div_pos _ hp
    simp only [odds,add_zero,sub_zero,log_one,sub_self]
    exact sub_pos.mpr (log_lt_log (by linarith) (by linarith))
  have h (a : ℝ) : Tendsto (fun δ => entropyDrop D a δ / δ) (𝓝[>] 0) (𝓝 (c*a)) := by
    have ha : HasDerivAt (fun z : ℝ => D-a*z) (-a) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).const_mul a).const_sub D
    have hf : HasDerivAt (entropyDrop D a) (c*a) 0 := by
      simpa [Function.comp_def,c] using!
        ((f_derivative hd).comp_of_eq 0 ha (by simp)).const_sub (f D)
    simpa [entropyDrop,smul_eq_mul,div_eq_mul_inv,mul_comm] using hf.tendsto_slope_zero_right
  have hu : c*(b*x)+b*(c*x) ≠ 0 := by positivity
  have he := (h x).div ((h (b*x)).add ((h x).const_mul b)) hu
  rw [show c*x/(c*(b*x)+b*(c*x)) = 1/(2*b) by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  simp only [Pi.div_apply,← mul_div_assoc,← add_div]
  exact div_div_div_cancel_right₀ hδ.ne' _ _

end
end S7
