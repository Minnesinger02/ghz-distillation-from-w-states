module

public import S7.Packing
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Ordered projections for a spectral test. The cutoff spaces may have
ties. Zero Gram–Schmidt vectors are removed before forming the basis. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ}

theorem ordered_projection (P : Fin n → Submodule ℂ E) (hp : Monotone P)
    (u : Fin n → E) (p : Fin n → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (σ : (E →L[ℂ] E) →+ ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (hcut : ∀ i, ∀ v ∈ P i, ‖v‖ = 1 → σ (rankOne ℂ v v) ≤ δ*p i) :
    ∃ S : Submodule ℂ E, (∀ i, ‖u i-S.starProjection (u i)‖^2 ≤
      ‖u i-(P i).starProjection (u i)‖^2) ∧ σ S.starProjection ≤ δ := by
  classical
  let f := fun i => (P i).starProjection (u i)
  let g := gramSchmidtNormed ℂ f
  let I := {i : Fin n // g i ≠ 0}
  let v : I → E := fun i => g i.val
  have ho : Orthonormal ℂ v := gramSchmidtNormed_orthonormal' f
  let U : Finset I := univ
  let S := Submodule.span ℂ (↑(U.image v) : Set E)
  have hg (i) : g i ∈ P i := by
    refine Submodule.smul_mem _ _ ?_
    have hle : Submodule.span ℂ (f '' Set.Iic i) ≤ P i := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,hj,rfl⟩
      exact hp hj ((P j).starProjection_apply_mem _)
    exact hle (gramSchmidt_mem_span ℂ f (le_refl i))
  have hf (i) : f i ∈ S := by
    have hmem : f i ∈ Submodule.span ℂ (Set.range g) := by
      unfold g
      rw [span_gramSchmidtNormed_range,span_gramSchmidt]
      exact Submodule.subset_span (Set.mem_range_self _)
    refine (show Submodule.span ℂ (Set.range g) ≤ S from Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨j,rfl⟩
    by_cases hj : g j = 0
    · rw [hj]; exact S.zero_mem
    exact Submodule.subset_span (mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,rfl⟩)
  refine ⟨S,fun i => ?_,?_⟩
  · apply pow_le_pow_left₀ (norm_nonneg _)
    rw [Submodule.starProjection_minimal]
    exact ciInf_le (f:=fun x : S => ‖u i-(x:E)‖)
      ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩ ⟨f i,hf i⟩
  let b := OrthonormalBasis.span ho U
  rw [b.starProjection_eq_sum_rankOne,map_sum]
  have hi : Function.Injective (fun j : U => j.val.val) :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hsum : ∑ i, δ*p i = δ := by rw [← mul_sum,hs,mul_one]
  refine le_trans ?_ hsum.le
  refine sum_le_sum_of_injOn _ hi.injOn (subset_univ _) (fun j _ => ?_)
    (fun i _ _ => mul_nonneg hd (hn i))
  simp only [b,OrthonormalBasis.span_apply]
  exact hcut j.val.val (v j.val) (hg _) (ho.1 _)

end
end S7
