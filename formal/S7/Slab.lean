module

public import S7.Kernel

/-! Convexity on the inner slab by restriction to affine lines.
Endpoint singularities are handled by continuity. -/
@[expose] public section
namespace S7
open Real Filter Set Topology
noncomputable section

def blend (t A B : ℝ) := (1-t)*A+t*B

theorem blend_deriv (A B t : ℝ) : HasDerivAt (fun u => blend u A B) (B-A) t := by
  convert (((hasDerivAt_id' t).const_sub 1).mul_const A).add
    ((hasDerivAt_id' t).mul_const B) using 1
  · rfl
  ring

theorem slab_blend {z A X B Y t : ℝ} (h : slab z A X) (k : slab z B Y)
    (ht : t ∈ Icc (0:ℝ) 1) : slab z (blend t A B) (blend t X Y) := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  unfold slab blend
  refine ⟨add_nonneg (mul_nonneg ht₁ h.1) (mul_nonneg ht₀ k.1),
    add_le_add (mul_le_mul_of_nonneg_left h.2.1 ht₁)
      (mul_le_mul_of_nonneg_left k.2.1 ht₀),?_⟩
  linarith [mul_le_mul_of_nonneg_left h.2.2 ht₁, mul_le_mul_of_nonneg_left k.2.2 ht₀]

theorem blend_strict {A X B Y t : ℝ} (h : 0 ≤ A ∧ A ≤ X) (k : 0 < B ∧ B < Y)
    (ht : t ∈ Ioc (0:ℝ) 1) : 0 < blend t A B ∧ blend t A B < blend t X Y := by
  have ht₁ := sub_nonneg.mpr ht.2
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg ht₁ h.1) (mul_pos ht.1 k.1),
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.2 ht₁)
      (mul_lt_mul_of_pos_left k.2 ht.1)⟩

theorem innerK_segment {z A X B Y : ℝ} (hz : 0 < z) (h : slab z A X) (k : slab z B Y)
    (hB : 0 < B ∧ B < Y) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => innerK z (blend t A B) (blend t X Y)) := by
  let a := fun t => blend t A B
  let x := fun t => blend t X Y
  let F := fun t => innerK z (a t) (x t)
  let F' := fun t => dInnerK z (B-A) (Y-X) (a t) (x t)
  have ha : ∀ t, HasDerivAt a (B-A) t := blend_deriv A B
  have hx : ∀ t, HasDerivAt x (Y-X) t := blend_deriv X Y
  have hcont : ContinuousOn F (Icc (0:ℝ) 1) := by
    intro t ht
    exact innerK_limit hz.le (slab_blend h k ht)
      (eventually_mem_nhdsWithin.mono (fun _ h' => slab_blend h k h'))
      (ha t).continuousAt.continuousWithinAt.tendsto (hx t).continuousAt.continuousWithinAt.tendsto
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have ht' := blend_strict ⟨h.1,h.2.1⟩ hB (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)
    exact innerK_derivative hz.le (slab_blend h k ⟨ht.1.le,ht.2.le⟩) ht'.1 (ha t) (hx t)
  have hdd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt F' d t ∧ 0 ≤ d := by
    intro t ht
    have ht' := blend_strict ⟨h.1,h.2.1⟩ hB (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)
    exact dInnerK_nonneg hz (slab_blend h k ⟨ht.1.le,ht.2.le⟩)
      ht'.1 ht'.2 (ha t) (hx t)
  have hm : MonotoneOn F' (Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro t ht
      obtain ⟨_,d,_⟩ := hdd t ht
      exact d.continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro t ht
      obtain ⟨_,d,_⟩ := hdd t ht
      exact d.differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro t ht
      obtain ⟨_,d,nn⟩ := hdd t ht
      rw [d.deriv]
      exact nn
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont
  · rw [interior_Icc]
    exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs t ht hst
    rw [(hd s hs).deriv,(hd t ht).deriv]
    exact hm hs ht hst

theorem innerK_anti {z A B X : ℝ} (hz : 0 ≤ z) (h : 0 ≤ A) (hAB : A ≤ B)
    (hB : slab z B X) : innerK z B X ≤ innerK z A X := by
  have hsl : ∀ t ∈ Icc A B, slab z t X := fun t ht =>
    ⟨le_trans h ht.1, le_trans ht.2 hB.2.1, by linarith [ht.2,hB.2.2]⟩
  have hm : AntitoneOn (fun t => innerK z t X) (Icc A B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc A B)
    · intro t ht
      exact innerK_limit hz (hsl _ ht)
        (eventually_mem_nhdsWithin.mono (fun s hs => hsl s hs))
        (continuousWithinAt_id.tendsto) tendsto_const_nhds
    · rw [interior_Icc]
      intro t ht
      exact (innerK_derivative hz (hsl t ⟨ht.1.le,ht.2.le⟩)
        (lt_of_le_of_lt h ht.1) (hasDerivAt_id' t)
        (hasDerivAt_const t X)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht₀ := lt_of_le_of_lt h ht.1
      have ht' := hsl t ⟨ht.1.le,ht.2.le⟩
      have hx := ht₀.trans_le ht'.2.1
      have d := innerK_derivative hz ht' ht₀ (hasDerivAt_id' t) (hasDerivAt_const t X)
      rw [d.deriv]
      obtain ⟨_,h₂,h₃⟩ := slab_det hz ht'
      have he : 0 < (1+z)*X*t := by positivity
      have hh : sh (X*(t+z*X)) ≤ sh ((1+z)*X*t) :=
        series_mono good_c (by linarith) (by linarith) (by linarith)
      simp only [dInnerK, mul_one, mul_zero, add_zero, sub_nonpos]
      exact mul_le_mul_of_nonneg_right hh hx.le
  exact hm (left_mem_Icc.mpr hAB) (right_mem_Icc.mpr hAB) hAB

end
end S7
