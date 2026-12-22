module

public import S7.ChoiStep
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! An untouched finite reference may be entangled with the laboratory.
The event identity holds for every block of the joint matrix. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

open scoped Kronecker
variable {Ω X Y Z : Type} [MeasurableSpace Ω] [Fintype X]
    [Fintype Z] [DecidableEq Z]

def choiBlock (A : Matrix (X × Z) (X × Z) ℂ) (u v : Z) : Matrix X X ℂ :=
  Matrix.of fun i j => A (i,u) (j,v)

theorem choi_tensor_block (K : Matrix Y X ℂ) (A : Matrix (X × Z) (X × Z) ℂ)
    (a b : Y) (u v : Z) :
    ((K ⊗ₖ (1 : Matrix Z Z ℂ)) * A * (K ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ) (a,u) (b,v) =
      (K * choiBlock A u v * Kᴴ) a b := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,choiBlock,Matrix.of_apply]
  simp [mul_ite,ite_mul,apply_ite (starRingEnd ℂ)]

variable [Fintype Y] [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    {C : ChoiMeasure Ω (X × Y)}

theorem choi_ancilla_event (U : ChoiColumns C) (A : Matrix (X × Z) (X × Z) ℂ)
    (a b : Y) (u v : Z) :
    let K := fun w => choiKraus U w ⊗ₖ (1 : Matrix Z Z ℂ)
    Integrable (fun w => (K w * A * (K w)ᴴ) (a,u) (b,v)) (choiRecords C) ∧
    ∀ s : Set Ω, MeasurableSet s →
      (∫ w in s ×ˢ Set.univ, (K w * A * (K w)ᴴ) (a,u) (b,v) ∂choiRecords C) =
        choiMap C s (choiBlock A u v) a b := by
  dsimp only
  simp_rw [choi_tensor_block]
  exact choi_kraus_event U (choiBlock A u v) a b

end
end S7
