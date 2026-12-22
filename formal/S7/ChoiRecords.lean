module

public import S7.ChoiDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-! Refine the outcome by one finite column label. A diagonal entry
controls integrability even when the reference measure has atoms or is zero. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω D : Type} [MeasurableSpace Ω] [Fintype D]
  [MeasurableSpace D] [MeasurableSingletonClass D] {C : ChoiMeasure Ω D}

def choiRecords (C : ChoiMeasure Ω D) : Measure (Ω × D) :=
  (choiReference C).prod Measure.count

def choiColumn (U : ChoiColumns C) (i : D) (w : Ω × D) : ℂ := U.col w.1 i w.2

theorem choi_column_measurable (U : ChoiColumns C) (i : D) :
    Measurable (choiColumn U i) :=
  measurable_from_prod_countable_left fun k => U.meas i k

theorem choi_column_square (U : ChoiColumns C) (i : D) :
    Integrable (fun w => ‖choiColumn U i w‖^2) (choiRecords C) := by
  have hm : Measurable fun w => ‖choiColumn U i w‖^2 :=
    (choi_column_measurable U i).norm.pow_const _
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Filter.Eventually.of_forall fun _ => integrable_count_iff.mpr (hasSum_fintype _).summable
  · simp_rw [integral_count,norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
    have h : Integrable (fun z => (∑ k, U.col z i k * conj (U.col z i k)).re)
        (choiReference C) := (U.summable i i).re
    simpa only [Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
      choiColumn] using h

theorem choi_entry_integrable (U : ChoiColumns C) (i j : D) :
    Integrable (fun w => choiColumn U i w * conj (choiColumn U j w)) (choiRecords C) := by
  have hm : Measurable (fun w => choiColumn U i w * conj (choiColumn U j w)) :=
    (choi_column_measurable U i).mul (Complex.continuous_conj.measurable.comp
      (choi_column_measurable U j))
  refine ((choi_column_square U i).add (choi_column_square U j)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  simp only [norm_mul,Complex.norm_conj,Pi.add_apply]
  nlinarith [sq_nonneg (‖choiColumn U i w‖-‖choiColumn U j w‖),
    sq_nonneg ‖choiColumn U i w‖,sq_nonneg ‖choiColumn U j w‖]

theorem choi_entry_disintegration (U : ChoiColumns C) (i j : D)
    {s : Set Ω} (hs : MeasurableSet s) :
    (∫ w in s ×ˢ Set.univ, choiColumn U i w * conj (choiColumn U j w)
      ∂choiRecords C) = choiEvent C s i j := by
  unfold choiRecords
  rw [setIntegral_prod _ (choi_entry_integrable U i j).integrableOn]
  simp_rw [setIntegral_univ,integral_count]
  exact U.events i j hs

end
end S7
