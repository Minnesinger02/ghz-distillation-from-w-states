module

public import S7.Slab

/-! Convexity of the full kernel on the closed triangle. Truncating
A to min(A,X) is a concave substitution in a nonincreasing coordinate,
so no differentiability assertion at the join is needed. -/
@[expose] public section
namespace S7
open Filter Set Topology
noncomputable section

theorem innerK_bound_open {z A X B Y t : ℝ} (hz : 0 < z)
    (h : slab z A X) (k : slab z B Y) (hB : 0 < B ∧ B < Y) (ht : t ∈ Icc (0:ℝ) 1) :
    innerK z (blend t A B) (blend t X Y) ≤ blend t (innerK z A X) (innerK z B Y) := by
  have hc := innerK_segment hz h k hB
  have h' := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simpa [smul_eq_mul, blend] using h'

theorem innerK_bound {z A X B Y t : ℝ} (hz : 0 < z)
    (h : slab z A X) (k : slab z B Y) (ht : t ∈ Icc (0:ℝ) 1) :
    innerK z (blend t A B) (blend t X Y) ≤ blend t (innerK z A X) (innerK z B Y) := by
  let c := 1/(3+2*z)
  have cp : 0 < c := by unfold c; positivity
  have ck : slab z c (2*c) := by
    refine ⟨cp.le,by linarith,?_⟩
    unfold c
    apply le_of_eq
    field_simp
    ring
  let a := fun u => blend u B c
  let x := fun u => blend u Y (2*c)
  have ha : Tendsto a (𝓝[>] 0) (𝓝 B) := by
    have hd : Tendsto a (𝓝[>] 0) (𝓝 (a 0)) :=
      (blend_deriv B c 0).continuousAt.continuousWithinAt.tendsto
    simpa [a,blend] using hd
  have hx : Tendsto x (𝓝[>] 0) (𝓝 Y) := by
    have hd : Tendsto x (𝓝[>] 0) (𝓝 (x 0)) :=
      (blend_deriv Y (2*c) 0).continuousAt.continuousWithinAt.tendsto
    simpa [x,blend] using hd
  have hk : ∀ᶠ u in 𝓝[>] (0:ℝ), slab z (a u) (x u) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact slab_blend k ck ⟨hu.1.le,hu.2.le⟩
  have hl := innerK_limit hz.le (slab_blend h k ht)
    (a:=fun u => blend t A (a u)) (x:=fun u => blend t X (x u))
    (hk.mono (fun u hu => slab_blend h hu ht))
    (tendsto_const_nhds.add (ha.const_mul t)) (tendsto_const_nhds.add (hx.const_mul t))
  have hr := innerK_limit hz.le k hk ha hx
  apply le_of_tendsto_of_tendsto hl
    (tendsto_const_nhds.add (hr.const_mul t))
  filter_upwards [hk, Ioo_mem_nhdsGT zero_lt_one] with u hu hu'
  exact innerK_bound_open hz h hu
    (blend_strict ⟨k.1,k.2.1⟩ ⟨cp,by linarith⟩ ⟨hu'.1,hu'.2.le⟩) ht

def triangle (z : ℝ) : Set (ℝ × ℝ) :=
  {u | 0 ≤ u.1 ∧ 0 ≤ u.2 ∧ u.1+(1+z)*u.2 ≤ 1}

theorem triangle_slab {z A X : ℝ} (h : (A,X) ∈ triangle z) : slab z (min A X) X := by
  change 0 ≤ A ∧ 0 ≤ X ∧ A+(1+z)*X ≤ 1 at h
  exact ⟨le_min h.1 h.2.1,min_le_right _ _,by linarith [min_le_left A X,h.2.2]⟩

theorem triangle_blend {z A X B Y t : ℝ}
    (h : (A,X) ∈ triangle z) (k : (B,Y) ∈ triangle z) (ht : t ∈ Icc (0:ℝ) 1) :
    (blend t A B,blend t X Y) ∈ triangle z := by
  change 0 ≤ A ∧ 0 ≤ X ∧ A+(1+z)*X ≤ 1 at h
  change 0 ≤ B ∧ 0 ≤ Y ∧ B+(1+z)*Y ≤ 1 at k
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  simp only [triangle, mem_ofPred_eq, blend]
  refine ⟨add_nonneg (mul_nonneg ht₁ h.1) (mul_nonneg ht₀ k.1),
    add_nonneg (mul_nonneg ht₁ h.2.1) (mul_nonneg ht₀ k.2.1),?_⟩
  linarith [mul_le_mul_of_nonneg_left h.2.2 ht₁, mul_le_mul_of_nonneg_left k.2.2 ht₀]

theorem kernelK_anti {z A B X : ℝ} (hz : 0 ≤ z) (h : 0 ≤ A) (hab : A ≤ B)
    (k : (B,X) ∈ triangle z) : kernelK z B X ≤ kernelK z A X :=
  innerK_anti hz (le_min h k.2.1) (min_le_min_right X hab) (triangle_slab k)

theorem kernelK_bound {z A X B Y t : ℝ} (hz : 0 ≤ z)
    (h : (A,X) ∈ triangle z) (k : (B,Y) ∈ triangle z) (ht : t ∈ Icc (0:ℝ) 1) :
    kernelK z (blend t A B) (blend t X Y) ≤ blend t (kernelK z A X) (kernelK z B Y) := by
  rcases hz.eq_or_lt with he | hz'
  · subst z
    simp [kernelK,innerK,blend]
  have h₁ := triangle_slab h
  have h₂ := triangle_slab k
  have h₃ := triangle_slab (triangle_blend h k ht)
  have h₄ := slab_blend h₁ h₂ ht
  refine le_trans (innerK_anti hz h₄.1 ?_ h₃) (innerK_bound hz' h₁ h₂ ht)
  refine le_min ?_ h₄.2.1
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) ht.1)

/-- Equation (34) on the whole closed feasible region. -/
theorem kernel_convex {z : ℝ} (hz : 0 ≤ z) :
    ConvexOn ℝ (triangle z) (fun u => kernelK z u.1 u.2) := by
  constructor
  · rintro ⟨A,X⟩ h ⟨B,Y⟩ k a b ha hb he
    have ht : b ∈ Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
    rw [show a=1-b by linarith]
    exact triangle_blend h k ht
  · rintro ⟨A,X⟩ h ⟨B,Y⟩ k a b ha hb he
    have ht : b ∈ Icc (0:ℝ) 1 := ⟨hb, by linarith⟩
    rw [show a=1-b by linarith]
    exact kernelK_bound hz h k ht

end
end S7
