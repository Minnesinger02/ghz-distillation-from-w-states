module

public import S7.Ordered

/-! Spectral flag ensembles and threshold subspaces. The likelihood
test uses p δ < q and so never takes the logarithm of a zero eigenvalue. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype J]

theorem operator_finite (T : E →L[ℂ] E) : (spectrum ℝ T).Finite := by
  let e : (E →L[ℂ] E) ≃ₐ[ℂ] (E →ₗ[ℂ] E) :=
    { LinearMap.toContinuousLinearMap.symm with
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  rw [← spectrum.preimage_algebraMap ℂ,← AlgEquiv.spectrum_eq e T]
  exact (Module.End.finite_spectrum _).preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

def cutoff (b : OrthonormalBasis J ℂ E) (q : J → ℝ) (t : ℝ) : Submodule ℂ E where
  carrier := {x | ∀ k, t < q k → ⟪b k,x⟫_ℂ = 0}
  zero_mem' := fun k _ => inner_zero_right _
  add_mem' := by
    intro x y hx hy k hk
    rw [inner_add_right,hx k hk,hy k hk,zero_add]
  smul_mem' := by
    intro c x hx k hk
    rw [inner_smul_right,hx k hk,mul_zero]

omit [FiniteDimensional ℂ E] in
theorem cutoff_mono (b : OrthonormalBasis J ℂ E) (q : J → ℝ) :
    Monotone (cutoff b q) :=
  fun _ _ h _ hx k hk => hx k (h.trans_lt hk)

omit [FiniteDimensional ℂ E] in
theorem cutoff_mass (b : OrthonormalBasis J ℂ E) (q : J → ℝ) (t : ℝ)
    (x : E) (hx : x ∈ cutoff b q t) (hu : ‖x‖ = 1) :
    ∑ k, q k*‖⟪b k,x⟫_ℂ‖^2 ≤ t := by
  have h : t * (∑ k, ‖⟪b k,x⟫_ℂ‖^2) = t := by rw [b.sum_sq_norm_inner_right,hu]; simp
  refine le_trans ?_ h.le
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rcases le_or_gt (q k) t with hk|hk
  · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  simp [hx k hk]

def rejected (b : OrthonormalBasis J ℂ E) (q : J → ℝ) (t : ℝ) (x : E) :=
  ∑ k, if t < q k then ‖⟪b k,x⟫_ℂ‖^2 else 0

theorem cutoff_error (b : OrthonormalBasis J ℂ E) (q : J → ℝ) (t : ℝ) (x : E) :
    ‖x-(cutoff b q t).starProjection x‖^2 = rejected b q t x := by
  let P := cutoff b q t
  rw [← b.sum_sq_norm_inner_right]
  refine sum_congr rfl fun k _ => ?_
  split
  next h =>
    have he : ⟪b k,P.starProjection x⟫_ℂ = 0 := (P.starProjection_apply_mem x) k h
    rw [inner_sub_right,he,sub_zero]
  next h =>
    have hk : b k ∈ P := by
      intro j hj
      exact b.orthonormal.2 (show j ≠ k by rintro rfl; exact h hj)
    have hz : ⟪b k,x-P.starProjection x⟫_ℂ = 0 := P.sub_starProjection_mem_orthogonal x _ hk
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

def vectorState (x : E) : (E →L[ℂ] E) →+ ℝ where
  toFun := fun T => (⟪T x,x⟫_ℂ).re
  map_zero' := by simp
  map_add' := by intro T U; simp [inner_add_left]

omit [FiniteDimensional ℂ E] in
theorem vector_mono (x : E) : Monotone (vectorState x) := by
  intro A B h
  rw [← sub_nonneg,← map_sub]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).re_inner_nonneg_left x

theorem vector_miss (x : E) (P : Submodule ℂ E) :
    vectorState x (1-P.starProjection) = ‖x-P.starProjection x‖^2 := by
  rw [← P.starProjection_orthogonal',← P.starProjection_orthogonal_val]
  exact Pᗮ.re_inner_starProjection_eq_normSq x

end
end S7
