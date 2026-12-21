module

public import S7.Site

/-! Partial trace by slicing the wavefunction along one site. -/
@[expose] public section
namespace S7
open Finset Function ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D]

abbrev Rest (i : ι) (D : Type) := {j : ι // j ≠ i} → D

def slice (i : ι) (x : Register (ι → D)) (z : Rest i D) : Register D :=
  WithLp.toLp 2 fun a => x ((Equiv.funSplitAt i D).symm (a,z))

theorem slice_at (i : ι) (x : Register (ι → D)) (A : Register D →L[ℂ] Register D)
    (z : Rest i D) : slice i (atSite i A x) z = A (slice i x z) := by
  let e := Equiv.funSplitAt i D
  ext a
  have he : (e.symm (a,z)) i = a := congrArg Prod.fst (e.apply_symm_apply (a,z))
  have hh : fibre i x (e.symm (a,z)) = slice i x z := by
    ext b
    have hb : update (e.symm (a,z)) i b = e.symm (b,z) := by
      apply e.injective
      rw [e.apply_symm_apply]
      refine Prod.ext (update_self _ _ _) ?_
      funext j
      change update (e.symm (a,z)) i b j.val = z j
      rw [update_of_ne j.property]
      exact congrFun (congrArg Prod.snd (e.apply_symm_apply (a,z))) j
    change x (update (e.symm (a,z)) i b) = x (e.symm (b,z))
    rw [hb]
  change atSite i A x (e.symm (a,z)) = _
  rw [atSite_apply,he,hh]

theorem slice_inner (i : ι) (x y : Register (ι → D)) :
    ⟪x,y⟫_ℂ = ∑ z, ⟪slice i x z,slice i y z⟫_ℂ := by
  rw [PiLp.inner_apply,← (Equiv.funSplitAt i D).symm.sum_comp (fun j => ⟪x j,y j⟫_ℂ),
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem site_mono (i : ι) : Monotone (siteHom (D:=D) i) := by
  intro A B h
  rw [← sub_nonneg,← map_sub,nonneg_iff_isPositive,isPositive_iff]
  have hh := nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  change (atSite i (B-A)).IsSymmetric ∧ _
  constructor
  · intro x y
    change ⟪atSite i (B-A) x,y⟫_ℂ = ⟪x,atSite i (B-A) y⟫_ℂ
    rw [slice_inner i,slice_inner i x]
    exact sum_congr rfl fun z _ => by rw [slice_at,slice_at]; exact hh.isSymmetric _ _
  intro x
  change 0 ≤ ⟪atSite i (B-A) x,x⟫_ℂ
  rw [slice_inner i]
  exact sum_nonneg fun z _ => by rw [slice_at]; exact hh.inner_nonneg_left _

def reduceTo (i : ι) (x : Register (ι → D)) :=
  ∑ z, rankOne ℂ (slice i x z) (slice i x z)

theorem reduce_pos (i : ι) (x : Register (ι → D)) : 0 ≤ reduceTo i x := by
  apply sum_nonneg
  intro z _
  rw [nonneg_iff_isPositive,isPositive_iff_complex]
  intro y
  rw [rankOne_apply,inner_smul_left,Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem reduce_trace (i : ι) (x : Register (ι → D)) (A : Register D →L[ℂ] Register D) :
    trState (reduceTo i x) A = vectorState x (atSite i A) := by
  change _ = (⟪atSite i A x,x⟫_ℂ).re
  rw [slice_inner i,Complex.re_sum]
  simp only [reduceTo,trState,toLinearMap_sum,mul_sum,map_sum,Complex.re_sum]
  exact sum_congr rfl fun z _ => by
    rw [slice_at]
    exact congrFun (trace_pure (slice i x z)) A

end
end S7
