module

public import S7.CPMeasure

/-! Each local CP instrument has a measurable refinement. The construction
is fixed before an input or a reference system is chosen. Its normalization
holds on the whole input space. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

open scoped Kronecker
variable {Ω X Y Z : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [DecidableEq X]

def cpColumns (P : CPMeasure Ω X Y) : ChoiColumns (cpChoi P) :=
  Classical.choice (choi_columns_exist (cpChoi P))

def cpKraus (P : CPMeasure Ω X Y) (w : Ω × (X × Y)) : Matrix Y X ℂ :=
  choiKraus (cpColumns P) w

theorem cp_reference (P : CPMeasure Ω X Y) {s : Set Ω} (hs : MeasurableSet s) :
    (choiReference (cpChoi P)).real s =
      (∑ i : X × Y, P.op s (Matrix.single i.1 i.1 1) i.2 i.2).re := by
  rw [choi_reference_apply _ hs]
  simp only [Matrix.trace,Matrix.diag_apply,choiEvent,cpChoi,Matrix.of_apply,
    cp_entry_apply P _ _ hs]

variable [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]

theorem cp_refinement (P : CPMeasure Ω X Y) :
    let μ := choiRecords (cpChoi P)
    let K := cpKraus P
    (∀ a i, Measurable fun w => K w a i) ∧
    (∀ x, Integrable (fun w => colMass ((K w).mulVecLin x)) μ ∧
      (∫ w, colMass ((K w).mulVecLin x) ∂μ) = (P.op Set.univ (choiPure x)).trace.re ∧
      (∫ w, colMass ((K w).mulVecLin x) ∂μ) ≤ colMass x) ∧
    (∀ A a b, Integrable (fun w => (K w * A * (K w)ᴴ) a b) μ ∧
      ∀ s : Set Ω, MeasurableSet s →
        (∫ w in s ×ˢ Set.univ, (K w * A * (K w)ᴴ) a b ∂μ) = P.op s A a b) := by
  dsimp only
  refine ⟨choi_kraus_measurable (cpColumns P),fun x => ?_,fun A a b => ?_⟩
  · have h := choi_kraus_mass (cpColumns P) x
    have he : (∫ w, colMass ((cpKraus P w).mulVecLin x) ∂choiRecords (cpChoi P)) =
        choiMass (cpChoi P) Set.univ x := by
      simpa [cpKraus] using h.2 Set.univ MeasurableSet.univ
    refine ⟨h.1,?_,he.trans_le (cp_choi_tni P x)⟩
    rw [he,choiMass,cp_event_map P MeasurableSet.univ,Matrix.trace,Complex.re_sum]
    rfl
  · have h := choi_kraus_event (cpColumns P) A a b
    refine ⟨h.1,fun s hs => ?_⟩
    exact (h.2 s hs).trans (congrArg (fun M : Matrix Y Y ℂ => M a b) (cp_event_map P hs A))

theorem cp_entangled_event [Fintype Z] [DecidableEq Z] (P : CPMeasure Ω X Y)
    (A : Matrix (X × Z) (X × Z) ℂ) (i j : Y × Z) :
    let K := fun w => cpKraus P w ⊗ₖ (1 : Matrix Z Z ℂ)
    let μ := choiRecords (cpChoi P)
    Integrable (fun w => (K w * A * (K w)ᴴ) i j) μ ∧
    ∀ s : Set Ω, MeasurableSet s →
      (∫ w in s ×ˢ Set.univ, (K w * A * (K w)ᴴ) i j ∂μ) = cpExtension (P.op s) A i j := by
  have h := choi_ancilla_event (cpColumns P) A i.1 j.1 i.2 j.2
  exact ⟨h.1,fun s hs => (h.2 s hs).trans
    (congrArg (fun M : Matrix Y Y ℂ => M i.1 j.1) (cp_event_map P hs _))⟩

end
end S7
