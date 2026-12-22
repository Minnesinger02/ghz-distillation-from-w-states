module

public import S7.ChoiRecords
public import S7.Laboratory

/-! Coordinates of the refined instrument. Integrating the refined
outputs over an event gives its original action on every input matrix.
Taking a rank-one input gives the norm identity on the whole local space. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω X Y : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    {C : ChoiMeasure Ω (X × Y)}

def choiMap (C : ChoiMeasure Ω (X × Y)) (s : Set Ω) (A : Matrix X X ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun a b => ∑ j, ∑ i, choiEvent C s (i,a) (j,b) * A i j

def choiKraus (U : ChoiColumns C) (w : Ω × (X × Y)) : Matrix Y X ℂ :=
  Matrix.of fun a i => choiColumn U (i,a) w

theorem choi_kraus_measurable (U : ChoiColumns C) (a : Y) (i : X) :
    Measurable fun w => choiKraus U w a i := choi_column_measurable U (i,a)

theorem choi_kraus_event (U : ChoiColumns C) (A : Matrix X X ℂ) (a b : Y) :
    Integrable (fun w => (choiKraus U w * A * (choiKraus U w)ᴴ) a b) (choiRecords C) ∧
    ∀ s : Set Ω, MeasurableSet s →
      (∫ w in s ×ˢ Set.univ, (choiKraus U w * A * (choiKraus U w)ᴴ) a b
        ∂choiRecords C) = choiMap C s A a b := by
  let g (j i : X) (w : Ω × (X × Y)) :=
    choiColumn U (i,a) w * conj (choiColumn U (j,b) w) * A i j
  have h (j i : X) : Integrable (g j i) (choiRecords C) :=
    (choi_entry_integrable U (i,a) (j,b)).mul_const _
  have ht (j : X) : Integrable (fun w => ∑ i, g j i w) (choiRecords C) :=
    integrable_finsetSum _ fun i _ => h j i
  have he (w : Ω × (X × Y)) :
      (choiKraus U w * A * (choiKraus U w)ᴴ) a b = ∑ j, ∑ i, g j i w := by
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    exact mul_right_comm _ _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun j _ => ht j,?_⟩
  intro s hs
  rw [integral_finsetSum _ fun j _ => (ht j).integrableOn]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => (h j i).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  exact (integral_mul_const _ _).trans (congrArg (· * A i j)
    (choi_entry_disintegration U (i,a) (j,b) hs))

def choiPure (x : X → ℂ) : Matrix X X ℂ :=
  Matrix.of fun i j => x i * conj (x j)

def choiMass (C : ChoiMeasure Ω (X × Y)) (s : Set Ω) (x : X → ℂ) :=
  ∑ a : Y, (choiMap C s (choiPure x) a a).re

omit [Fintype Y] [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)] in
theorem choi_pure_diag (K : Matrix Y X ℂ) (x : X → ℂ) (a : Y) :
    (K * choiPure x * Kᴴ) a a = ↑(‖K.mulVecLin x a‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,
    Matrix.conjTranspose_apply,choiPure,Matrix.of_apply,map_sum,map_mul]
  rw [mul_comm (∑ _ : X, _),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change K a i * (x i * conj (x j)) * conj (K a j) =
    conj (K a j) * conj (x j) * (K a i * x i)
  ring

theorem choi_kraus_mass (U : ChoiColumns C) (x : X → ℂ) :
    Integrable (fun w => colMass ((choiKraus U w).mulVecLin x)) (choiRecords C) ∧
    ∀ s : Set Ω, MeasurableSet s →
      (∫ w in s ×ˢ Set.univ, colMass ((choiKraus U w).mulVecLin x) ∂choiRecords C) =
        choiMass C s x := by
  have h (a : Y) := choi_kraus_event U (choiPure x) a a
  let f (a : Y) (w : Ω × (X × Y)) := (choiKraus U w * choiPure x * (choiKraus U w)ᴴ) a a
  have hi (a : Y) : Integrable (fun w => RCLike.re (f a w)) (choiRecords C) := (h a).1.re
  have he (w : Ω × (X × Y)) :
      colMass ((choiKraus U w).mulVecLin x) = ∑ a, RCLike.re (f a w) := by
    simp only [f,choi_pure_diag,RCLike.re_eq_complex_re,Complex.ofReal_re,colMass]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun a _ => hi a,?_⟩
  intro s hs
  rw [integral_finsetSum _ fun a _ => (hi a).integrableOn]
  refine sum_congr rfl fun a _ => ?_
  exact (integral_re (h a).1.integrableOn).trans (congrArg RCLike.re ((h a).2 s hs))

end
end S7
