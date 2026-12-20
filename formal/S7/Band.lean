module

public import S7.Pooled

/-! A clipped layer in any order and a geometric mesh with a
telescoping integral. -/
@[expose] public section
namespace S7
open Finset Real MeasureTheory
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℝ}

def switchBand (a : ι → ℝ) (x y : ℝ) (S : Finset ι) (i : ι) :=
  if i ∈ S then clipped a x i else clipped a y i

theorem band_path (h : Valid univ a) {x y : ℝ} (hy : 0 < y) (hl : y ≤ x) :
    ∃ g, Pooled (clipped a x) (clipped a y) g ∧
      totalS (clipped a x) - totalS (clipped a y) - ∑ i, upperFee a x y i ≤ g := by
  let v := switchBand a x y
  have hb (S) (i) : 0 ≤ v S i ∧ v S i ≤ clipped a x i := by
    unfold v switchBand clipped
    split
    · exact ⟨le_min (h.nn i (mem_univ _)) (hy.le.trans hl),le_rfl⟩
    exact ⟨le_min (h.nn i (mem_univ _)) hy.le,min_le_min le_rfl hl⟩
  have hv (S) : Valid univ (v S) := ⟨fun i _ => (hb S i).1,
    (sum_le_sum fun i _ => (hb S i).2).trans (clip_valid h (hy.le.trans hl)).norm⟩
  have ht (S : Finset ι) : ∃ g, Pooled (v S) (clipped a y) g ∧
      totalS (v S)-totalS (clipped a y)-(∑ i ∈ S, upperFee a x y i) ≤ g := by
    induction S using Finset.induction_on with
    | empty =>
      have he : v ∅ = clipped a y := by ext; simp [v,switchBand]
      rw [he]; exact ⟨0,.stop (clip_valid h hy.le),by simp⟩
    | @insert i S hi ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      have he (j) (hj : j ≠ i) : v S j = v (insert i S) j := by simp [v,switchBand,hj]
      have hv0 : v (insert i S) i = min (a i) x := by simp [v,switchBand,clipped]
      have hv1 : v S i = min (a i) y := by simp [v,switchBand,hi,clipped]
      have hh : ∑ j ∈ univ.erase i, v (insert i S) j = ∑ j ∈ univ.erase i, v S j :=
        sum_congr rfl fun j hj => (he j (mem_erase.mp hj).1).symm
      have hown : partyS univ (v (insert i S)) i-partyS univ (v S) i ≤ upperFee a x y i := by
        unfold upperFee ownValue partyS
        rw [hh,hv0,hv1,← sub_mul,← sub_mul]
        apply mul_le_mul_of_nonneg_right _ log_two_pos.le
        simp only [mul_comm (min (a i) _)]
        exact scaled_gain (sum_nonneg fun j _ => (hb S j).1)
          (sum_le_sum fun j _ => (hb S j).2) (le_min (h.nn i (mem_univ _)) hy.le)
          (min_le_min le_rfl hl) (by rw [mul_comm]; exact clip_bound h (mem_univ i) (hy.le.trans hl))
      have hpath : Pooled (v (insert i S)) (clipped a y) (pay i (v (insert i S)) (v S)+g) := by
        rcases (hb (insert i S) i).1.eq_or_lt with hi0|hi0
        · have heq : v (insert i S) = v S := by
            funext j
            by_cases hj : j = i
            · rw [hj,← hi0]
              exact ((hb S i).1).antisymm (by rw [hi0,hv0,hv1]; exact min_le_min le_rfl hl)
            exact (he j hj).symm
          rw [heq,pay,sub_self,zero_add]
          exact hg
        exact .move i (hv _) hi0 (hb _ _).1 (by rw [hv0,hv1]; exact min_le_min le_rfl hl) he hg
      refine ⟨_,hpath,?_⟩
      unfold pay
      rw [sum_insert hi,sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i)]
      unfold totalS at *
      linarith only [hown,hg']
  have e : v univ = clipped a x := by ext; simp [v,switchBand]
  simpa only [e] using ht univ

def partialJ (a : ι → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, totalOwn univ a t

omit [DecidableEq ι] in
theorem totalOwn_nn (h : Valid univ a) {t : ℝ} (ht : 0 < t) :
    0 ≤ totalOwn univ a t := by
  classical
  by_cases he : moving univ a t = 0
  · simp [totalOwn,he]
  have hb := pool_bounds h.nn ht
  have hl := hb.2.2.2 he
  have hu : t+(pool univ a t-t) ≤ 1 := by linarith [h.norm,hb.2.1]
  have hw := w_mono (Set.left_mem_Icc.mpr (by norm_num))
    ⟨mul_nonneg ht.le (sub_nonneg.mpr hl),det_feasible ht.le (sub_nonneg.mpr hl) hu⟩
    (mul_nonneg ht.le (sub_nonneg.mpr hl))
  rw [w_zero] at hw
  exact mul_nonneg (div_nonneg (moving_nn ..) ht.le) hw

theorem partial_integrable (h : Valid univ a) (hr : 2 ≤ Fintype.card ι)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    IntervalIntegrable (totalOwn univ a) volume 0 x := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  rw [show totalOwn univ a = ownSum (univ.erase i) a (a i)
    from funext (own_erase (mem_univ i) a)]
  apply (height_rep (fun j _ => h.nn j (mem_univ _)) (h.nn i (mem_univ _))
    (by rw [add_sum_erase _ _ (mem_univ i)]; exact h.norm)).1.mono_set
  rw [Set.uIcc_of_le hx,Set.uIcc_of_le zero_le_one]
  exact Set.Icc_subset_Icc le_rfl hx'

theorem geometric_path (h : Valid univ a) (hr : 2 ≤ Fintype.card ι)
    {c : ℝ} (hc : 1 < c) (n : ℕ) :
    ∃ g, Pooled a (clipped a (c⁻¹^n)) g ∧
      totalS a-totalS (clipped a (c⁻¹^n))-c*(commonJ univ a-partialJ a (c⁻¹^n)) ≤ g := by
  have hp := zero_lt_one.trans hc
  induction n with
  | zero =>
    have he : clipped a 1 = a := by
      funext i; exact min_eq_left ((single_le_sum h.nn (mem_univ i)).trans h.norm)
    rw [pow_zero,he]
    exact ⟨0,.stop h,by simp [partialJ,commonJ]⟩
  | succ n ih =>
    let x := c⁻¹^n
    let y := c⁻¹^(n+1)
    have hx : 0 < x := by unfold x; positivity
    have hy : 0 < y := by unfold y; positivity
    have hx' : x ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc.le)
    have he : x = c*y := by unfold y x; rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    have hl : y ≤ x := he.symm ▸ le_mul_of_one_le_left hy.le hc.le
    obtain ⟨g,hg,hg'⟩ := ih
    obtain ⟨g',hg1,hg2⟩ := band_path h hy hl
    refine ⟨_,pooled_append hg hg1,?_⟩
    have ht := band_fee h hr hy hl hx' hc.le he.le
    have h1 := partial_integrable h hr hy.le (hl.trans hx')
    have h2 := partial_integrable h hr hx.le hx'
    have hj : (∫ t in y..x, totalOwn univ a t) = partialJ a x-partialJ a y := by
      unfold partialJ
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2))
    rw [hj] at ht
    change totalS a-totalS (clipped a x)-c*(commonJ univ a-partialJ a x) ≤ g at hg'
    change totalS a-totalS (clipped a y)-c*(commonJ univ a-partialJ a y) ≤ _
    linarith

end
end S7
