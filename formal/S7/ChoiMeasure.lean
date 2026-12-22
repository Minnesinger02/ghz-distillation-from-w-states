module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

/-! Appendix E. A positive matrix measure is specified by its finite
complex coordinate measures. No density is assumed. The trace dominates
every entry, even if the trace is identically zero. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω D : Type} [MeasurableSpace Ω] [Fintype D]

structure ChoiMeasure (Ω D : Type) [MeasurableSpace Ω] [Fintype D] where
  entry : D → D → ComplexMeasure Ω
  pos : ∀ s : Set Ω, MeasurableSet s →
    (Matrix.of (fun i j => entry i j s)).PosSemidef

def choiEvent (C : ChoiMeasure Ω D) (s : Set Ω) : Matrix D D ℂ :=
  Matrix.of (fun i j => C.entry i j s)

def choiTrace (C : ChoiMeasure Ω D) : SignedMeasure Ω :=
  ∑ i, (C.entry i i).re

theorem choi_trace_apply (C : ChoiMeasure Ω D) (s : Set Ω) :
    choiTrace C s = (choiEvent C s).trace.re := by
  rw [choiTrace,Matrix.trace,Complex.re_sum]
  suffices ∀ t : Finset D, (∑ i ∈ t, (C.entry i i).re) s =
      ∑ i ∈ t, (C.entry i i s).re from this univ
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha,sum_insert ha,_root_.add_apply,ih]
    rfl

theorem choi_trace_nonneg (C : ChoiMeasure Ω D) :
    (0 : SignedMeasure Ω) ≤[Set.univ] choiTrace C := by
  apply (VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ).mpr
  intro s hs _
  rw [_root_.zero_apply,choi_trace_apply]
  exact (Complex.nonneg_iff.mp (C.pos s hs).trace_nonneg).1

def choiReference (C : ChoiMeasure Ω D) : Measure Ω :=
  (choiTrace C).toMeasureOfZeroLE Set.univ MeasurableSet.univ (choi_trace_nonneg C)

instance choiReference_finite (C : ChoiMeasure Ω D) : IsFiniteMeasure (choiReference C) := by
  unfold choiReference
  infer_instance

theorem choi_reference_apply (C : ChoiMeasure Ω D) {s : Set Ω} (hs : MeasurableSet s) :
    (choiReference C).real s = (choiEvent C s).trace.re := by
  rw [choiReference,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hs,
    Set.univ_inter,choi_trace_apply]

theorem choi_entry_ac (C : ChoiMeasure Ω D) (i j : D) :
    C.entry i j ≪ᵥ (choiReference C).toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro s hs he
  rw [Measure.toENNRealVectorMeasure_apply,ite_eq_left hs] at he
  have hp : (choiEvent C s).PosSemidef := C.pos s hs
  have hz : (choiEvent C s).trace = 0 := by
    apply Complex.ext
    · rw [← choi_reference_apply C hs,measureReal_def,he]
      simp
    · exact (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  exact congrArg (fun A : Matrix D D ℂ => A i j) (hp.trace_eq_zero_iff.mp hz)

def choiRaw (C : ChoiMeasure Ω D) (z : Ω) : Matrix D D ℂ :=
  Matrix.of (fun i j => (C.entry i j).rnDeriv (choiReference C) z)

theorem choi_raw_integrable (C : ChoiMeasure Ω D) (i j : D) :
    Integrable (fun z => choiRaw C z i j) (choiReference C) :=
  ComplexMeasure.integrable_rnDeriv _ _

theorem choi_raw_event (C : ChoiMeasure Ω D) (i j : D) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ z in s, choiRaw C z i j ∂choiReference C) = choiEvent C s i j := by
  let c := C.entry i j
  let μ := choiReference C
  obtain ⟨hr,hi⟩ := (ComplexMeasure.absolutelyContinuous_ennreal_iff _ _).mp
    (choi_entry_ac C i j)
  change (∫ z in s, c.rnDeriv μ z ∂μ) = c s
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re,← integral_re (c.integrable_rnDeriv μ).integrableOn]
    change (∫ z in s, c.re.rnDeriv μ z ∂μ) = c.re s
    rw [← withDensityᵥ_apply (c.re.integrable_rnDeriv μ) hs,
      c.re.withDensityᵥ_rnDeriv_eq μ hr]
  · rw [← RCLike.im_eq_complex_im,← integral_im (c.integrable_rnDeriv μ).integrableOn]
    change (∫ z in s, c.im.rnDeriv μ z ∂μ) = c.im s
    rw [← withDensityᵥ_apply (c.im.integrable_rnDeriv μ) hs,
      c.im.withDensityᵥ_rnDeriv_eq μ hi]

end
end S7
