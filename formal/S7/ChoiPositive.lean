module

public import S7.ChoiMeasure

/-! A common null set for all quadratic forms. First prove the inequality
on a countable dense sequence, then use closedness on the whole space. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω D : Type} [MeasurableSpace Ω] [Fintype D]

theorem choi_ae_hermitian (C : ChoiMeasure Ω D) :
    ∀ᵐ z ∂choiReference C, (choiRaw C z).IsHermitian := by
  have ha : ∀ᵐ z ∂choiReference C, ∀ i j, star (choiRaw C z j i) = choiRaw C z i j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have h := choi_raw_integrable C j i
    have hi : Integrable (fun z => conj (choiRaw C z j i)) (choiReference C) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp h
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (choi_raw_integrable C i j) ?_
    intro s hs _
    change (∫ z in s, conj (choiRaw C z j i) ∂choiReference C) = _
    rw [integral_conj,choi_raw_event C j i hs,choi_raw_event C i j hs]
    exact (C.pos s hs).isHermitian.apply i j
  exact ha.mono fun _ h => Matrix.IsHermitian.ext h

theorem choi_ae_eval {μ : Measure Ω} {f : Ω → ℂ} (hf : Integrable f μ)
    (h : ∀ s, MeasurableSet s → 0 ≤ ∫ z in s, f z ∂μ) :
    ∀ᵐ z ∂μ, 0 ≤ f z := by
  have hr := ae_nonneg_of_forall_setIntegral_nonneg hf.re (by
    intro s hs _
    rw [integral_re hf.integrableOn]
    exact (RCLike.nonneg_iff.mp (h s hs)).1)
  have hi := Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ => (0:ℝ)) hf.im
    (integrable_zero _ _ _) (by
      intro s hs _
      rw [integral_im hf.integrableOn,integral_zero]
      exact (RCLike.nonneg_iff.mp (h s hs)).2)
  filter_upwards [hr,hi] with z hz hz'
  exact RCLike.nonneg_iff.mpr ⟨hz,hz'⟩

theorem choi_ae_test (C : ChoiMeasure Ω D) (x : D → ℂ) :
    ∀ᵐ z ∂choiReference C, 0 ≤ star x ⬝ᵥ (choiRaw C z *ᵥ x) := by
  have hi (i j : D) : Integrable (fun z => choiRaw C z i j * x j) (choiReference C) :=
    (choi_raw_integrable C i j).mul_const _
  have ho (i : D) : Integrable
      (fun z => star (x i) * (∑ j, choiRaw C z i j * x j)) (choiReference C) :=
    (integrable_finsetSum _ fun j _ => hi i j).const_mul _
  refine choi_ae_eval (integrable_finsetSum _ fun i _ => ho i) ?_
  intro s hs
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
  rw [integral_finsetSum _ fun i _ => (ho i).integrableOn]
  have he (i : D) :
      (∫ z in s, star (x i) * (∑ j, choiRaw C z i j * x j) ∂choiReference C) =
        star (x i) * (choiEvent C s *ᵥ x) i := by
    rw [integral_const_mul,integral_finsetSum _ fun j _ => (hi i j).integrableOn]
    simp_rw [integral_mul_const,choi_raw_event C _ _ hs]
    rfl
  simp_rw [he]
  exact (C.pos s hs).dotProduct_mulVec_nonneg x

theorem choi_ae_psd (C : ChoiMeasure Ω D) :
    ∀ᵐ z ∂choiReference C, (choiRaw C z).PosSemidef := by
  have hx := ae_all_iff.mpr fun n : ℕ =>
    choi_ae_test C (TopologicalSpace.denseSeq (D → ℂ) n)
  filter_upwards [choi_ae_hermitian C,hx] with z hh hh'
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh fun x => ?_
  have hc : Continuous fun x : D → ℂ => star x ⬝ᵥ (choiRaw C z *ᵥ x) := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
    fun_prop
  exact (TopologicalSpace.denseRange_denseSeq (D → ℂ)).induction_on x
    (isClosed_le continuous_const hc) hh'

end
end S7
