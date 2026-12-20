module

public import S7.Clipping

/-! A series proof of the curvature estimate in Lemma 5. In nats,
B(D) = w(D) - D w'(D) has slopes in [1/2,1] on the entire interval. -/
@[expose] public section
namespace S7
open Real Set Filter Topology
noncomputable section

theorem gc_bounds (n : ℕ) : 1/2 ≤ gc n ∧ gc n ≤ 1 := by
  unfold gc b
  constructor <;> field_simp <;> nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem g_bounds {D : ℝ} (h : 0 < D) (h' : D ≤ 1/4) :
    1/2 ≤ D*sg D ∧ D*sg D ≤ 1 := by
  let t := 1-4*D
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t < 1 := by unfold t; linarith
  have hg := summable_geometric_of_lt_one ht ht'
  have hh := series_summable good_gc ht ht'
  have he : (∑' n : ℕ, t^n) = (4*D)⁻¹ := by
    rw [tsum_geometric_of_lt_one ht ht',show 1-t=4*D by unfold t; ring]
  have lo := (hg.mul_left (1/2:ℝ)).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (gc_bounds n).1 (pow_nonneg ht _)) hh
  have hi := hh.tsum_le_tsum
    (fun n => mul_le_of_le_one_left (pow_nonneg ht _) (gc_bounds n).2) hg
  rw [tsum_mul_left,he] at lo
  rw [he] at hi
  change _ ≤ D*(4*series gc t) ∧ D*(4*series gc t) ≤ _
  unfold series
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 4)) h.le)
    field_simp
    exact le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)) h.le) ?_
  field_simp
  exact le_rfl

def curvB (D : ℝ) := w D - D * sh D

theorem curv_deriv {D : ℝ} (h : 0 < D) (h' : D ≤ 1/4) :
    HasDerivAt curvB (D*sg D) D := by
  convert (w_deriv h h').sub ((hasDerivAt_id' D).mul (sh_deriv h h')) using 1
  · rfl
  ring

theorem curv_cont : ContinuousOn curvB (Icc 0 (1/4)) := by
  intro x hx
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    have hw := w_continuous.continuousWithinAt (x:=0) (left_mem_Icc.mpr (by norm_num))
    change Tendsto curvB _ (𝓝 (curvB 0))
    have hz : curvB 0 = 0 := by simp [curvB]
    rw [hz]
    have ht : Tendsto w (𝓝[Icc 0 (1/4)] 0) (𝓝 0) := by simpa using hw.tendsto
    apply squeeze_zero' _ _ ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases ht.1.eq_or_lt with e|e
      · rw [← e,hz]
      have hl : 0 ≤ 1-4*t := by linarith [ht.2]
      have hu : 1-4*t < 1 := by linarith
      apply sub_nonneg.mpr
      unfold w sh
      refine mul_le_mul_of_nonneg_left ((series_summable good_c hl hu).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hl _))
        (series_summable good_odds hl hu)) e.le
      unfold c oddsCoeff
      field_simp
      linarith
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases ht.1.eq_or_lt with e|e
    · rw [← e,hz,w_zero]
    exact sub_le_self _ (mul_nonneg e.le (series_pos good_c
      (by linarith [ht.2]) (by linarith)).le)
  exact (curv_deriv hp hx.2).continuousAt.continuousWithinAt

theorem curv_secant {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1/4) :
    (v-u)/2 ≤ curvB v-curvB u ∧ curvB v-curvB u ≤ v-u := by
  rcases h.eq_or_lt with he|he
  · simp [he]
  have hc := curv_cont.mono (Icc_subset_Icc hu hv)
  have hd (t) (ht : t ∈ Ioo u v) :=
    curv_deriv (hu.trans_lt ht.1) (ht.2.le.trans hv)
  obtain ⟨t,ht,h'⟩ := exists_deriv_eq_slope curvB he hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  rw [(hd t ht).deriv] at h'
  have hh := g_bounds (hu.trans_lt ht.1) (ht.2.le.trans hv)
  rw [h'] at hh
  constructor
  · linarith [(le_div_iff₀ (sub_pos.mpr he)).mp hh.1]
  linarith [(div_le_iff₀ (sub_pos.mpr he)).mp hh.2]

end
end S7
