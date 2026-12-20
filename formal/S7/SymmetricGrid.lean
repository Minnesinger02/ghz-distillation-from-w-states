module

public import S7.Optimal

/-! Separate schedules starting at any common height x in [0,1/r]. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section

def equalValue (b : ℕ) (x : ℝ) :=
  ((b:ℝ)+1)/(2*b)*f (b*x^2)

def heightApprox (b : ℕ) (x t : ℝ) :=
  ((b:ℝ)+1)* ((1-t)/((b:ℝ)*(2+t))) * (f (b*x^2)-f (b*(x*t)^2))

theorem height_limit {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    Tendsto (fun q : ℕ => heightApprox b x (q:ℝ)⁻¹) atTop (𝓝 (equalValue b x)) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hc : ContinuousAt (heightApprox b x) 0 := by
    unfold heightApprox
    have := f_continuous
    fun_prop (disch := positivity)
  have he : heightApprox b x 0 = equalValue b x := by
    simp only [heightApprox,equalValue,mul_zero,zero_pow (by decide : 2 ≠ 0),f_zero,sub_zero,add_zero]
    ring
  rw [← he]
  exact hc.tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop

theorem any_grid {b q : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) {x : ℝ}
    (hx : 0 < x) (hu : ((b:ℝ)+1)*x ≤ 1) :
    ∃ c g, Schedule (range (b+1)) (fun _ => x) c g ∧ heightApprox b x (q:ℝ)⁻¹ ≤ g := by
  let m := q^2
  let d := x / (m:ℝ)
  have hm : q ≤ m := by unfold m; nlinarith
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < d := div_pos hx hp
  have he : (m:ℝ)*d = x := mul_div_cancel₀ x hp.ne'
  have hx' : d < x := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    nlinarith
  have hh := schedule_down hb hq hm hd (by rw [he]; exact hu)
  rw [he] at hh
  refine ⟨_,_,schedule_append (schedule_sweep hb hd hx' hu) hh,?_⟩
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hlt : (b:ℝ)*x^2 < 1/4 := by
    have he' : (b:ℝ)*x^2 ≤ Dmax b := by
      have hy : x ≤ 1/((b:ℝ)+1) := by rw [le_div_iff₀' (by positivity)]; exact hu
      unfold Dmax
      gcongr
    apply he'.trans_lt
    unfold Dmax
    field_simp
    nlinarith [sq_nonneg ((b:ℝ)-2)]
  have hnn : 0 ≤ sweepCredit hb x d := by
    simpa using sweep_credit_lower hb hd hx' hlt le_rfl
      (c:=0) (by rw [zero_mul]; exact mul_nonneg (sub_nonneg.mpr hx'.le) hd.le)
  apply le_add_of_nonneg_of_le hnn
  let F := fun i : ℕ => f ((b:ℝ)*((i:ℝ)*d)^2)
  have hf : heightApprox b x (q:ℝ)⁻¹ =
      ((b:ℝ)+1)*gridFactor b q*(F m-F q) := by
    have hq'' : (q:ℝ)*d = x*(q:ℝ)⁻¹ := by unfold d m; push_cast; field_simp
    have ht : (1-(q:ℝ)⁻¹) / ((b:ℝ)*(2+(q:ℝ)⁻¹)) = gridFactor b q := by
      have : (0:ℝ) < b := by linarith
      unfold gridFactor; field_simp
    unfold heightApprox F
    rw [ht,he,hq'']
  rw [hf,← sum_Ico_sub F hm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hqi,him⟩ := mem_Ico.mp hi
  have hi0 : (q:ℝ) ≤ i := by exact_mod_cast hqi
  have hi1 : (i:ℝ)+1 ≤ m := by exact_mod_cast him
  have hdelta : (b:ℝ)*(((i:ℝ)+1)*d)^2-(b:ℝ)*((i:ℝ)*d)^2 =
      (b:ℝ)*(2*(i:ℝ)+1)*d^2 := by ring
  unfold F
  push_cast
  refine sweep_credit_lower hb hd (by nlinarith) ?_ ?_ ?_
  · rw [← sub_pos,hdelta]; positivity
  · refine le_trans ?_ hlt.le
    rw [← he]
    gcongr
  rw [hdelta,← mul_assoc,show ((i:ℝ)*d-d)*d = ((i:ℝ)-1)*d^2 by ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold gridFactor
  field_simp
  linarith

end
end S7
