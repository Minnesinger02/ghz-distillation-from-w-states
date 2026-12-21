module

public import S7.Holevo

/-! Build eigenvalue data from positive operators and prove Holevo
monotonicity directly for ensembles of density matrices. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H G Y Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ G] [Fintype Y] [Fintype Z]

def spectralData (P : H →L[ℂ] H) (h : 0 ≤ P) : EigenData H (Fin (Module.finrank ℂ H)) where
  e := (IsSelfAdjoint.of_nonneg h).isSymmetric.eigenvectorBasis rfl
  p := (IsSelfAdjoint.of_nonneg h).isSymmetric.eigenvalues rfl
  nn i := by
    let hs := (IsSelfAdjoint.of_nonneg h).isSymmetric
    let v := hs.eigenvectorBasis rfl i
    have he : P v = (hs.eigenvalues rfl i:ℂ) • v := hs.apply_eigenvectorBasis rfl i
    have hx := vector_mono v h
    rw [map_zero] at hx
    change 0 ≤ (⟪P v,v⟫_ℂ).re at hx
    rw [he,inner_smul_left,inner_self_eq_norm_sq_to_K,
      show ‖v‖ = 1 from (hs.eigenvectorBasis rfl).orthonormal.norm_eq_one i] at hx
    simpa using hx

theorem spectral_obs (P : H →L[ℂ] H) (h : 0 ≤ P) :
    obs (spectralData P h) = trState P := by
  funext T
  exact (trace_diagonal P _ _ ((IsSelfAdjoint.of_nonneg h).isSymmetric.apply_eigenvectorBasis
    rfl) T).symm

def vonNeumann (P : H →L[ℂ] H) (h : 0 ≤ P) := vEntropy (spectralData P h)

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem push_pos (D : Channel Z H G) {P : H →L[ℂ] H} (h : 0 ≤ P) :
    0 ≤ push D P := by
  apply sum_nonneg
  intro z _
  exact nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp h).conj_adjoint _)

theorem channel_entropy (D : Channel Z H G) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    (P : Y → H →L[ℂ] H) (Q : H →L[ℂ] H) (hP : ∀ y, 0 ≤ P y) (hQ : 0 ≤ Q)
    (hm : ∀ T, trState Q T = ∑ y, p y*trState (P y) T) :
    vonNeumann (push D Q) (push_pos D hQ) -
      (∑ y, p y * vonNeumann (push D (P y)) (push_pos D (hP y))) ≤
    vonNeumann Q hQ - ∑ y, p y * vonNeumann (P y) (hP y) := by
  unfold vonNeumann
  refine holevo_dpi D hp (P:=fun y => spectralData (P y) (hP y))
    (U:=fun y => spectralData (push D (P y)) (push_pos D (hP y))) ?_ ?_ ?_
  · intro T
    simpa only [spectral_obs] using hm T
  · intro T
    simp only [spectral_obs,channel_trace,Function.comp_apply]
    exact hm _
  intro y
  rw [spectral_obs,spectral_obs,channel_trace]

end
end S7
