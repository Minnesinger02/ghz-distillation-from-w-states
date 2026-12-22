module

public import S7.ChoiAction
public import S7.Adaptive

/-! A local instrument, given in Choi coordinates on all measurable
outcome events. Its sole normalization condition is imposed on the
total event. The finite label set carries the discrete sigma algebra.
An adaptive continuation can ignore the refining label. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω Y : Type} [MeasurableSpace Ω] [Fintype Y] {n d : ℕ}
    {L : Lab n} [MeasurableSpace (L.basis × Y)] [MeasurableSingletonClass (L.basis × Y)]
    {C : ChoiMeasure Ω (L.basis × Y)}

def ChoiTNI {X : Type} [Fintype X] (B : ChoiMeasure Ω (X × Y)) :=
  ∀ x, choiMass B Set.univ x ≤ colMass x

theorem choi_full_mass (U : ChoiColumns C) (x : L.basis → ℂ) :
    (∫ w, colMass ((choiKraus U w).mulVecLin x) ∂choiRecords C) =
      choiMass C Set.univ x := by
  simpa using (choi_kraus_mass U x).2 Set.univ MeasurableSet.univ

def choiLocalStep (L : Lab n) [MeasurableSpace (L.basis × Y)]
    [MeasurableSingletonClass (L.basis × Y)] {C : ChoiMeasure Ω (L.basis × Y)}
    (ht : ChoiTNI C) (U : ChoiColumns C) : LocalStep L (choiRecords C) where
  out _ := Y
  fin _ := inferInstance
  K w := (choiKraus U w).mulVecLin
  measurableMass x := (choi_kraus_mass U x).1
  contract x := (choi_full_mass U x).trans_le (ht x)

theorem choi_local_refinement (ht : ChoiTNI C) :
    ∃ U : ChoiColumns C,
      (∀ a i, Measurable fun w => choiKraus U w a i) ∧
      (∀ A a b, Integrable (fun w =>
        (choiKraus U w * A * (choiKraus U w)ᴴ) a b) (choiRecords C) ∧
        ∀ s : Set Ω, MeasurableSet s →
          (∫ w in s ×ˢ Set.univ, (choiKraus U w * A * (choiKraus U w)ᴴ) a b
            ∂choiRecords C) = choiMap C s A a b) ∧
      (∀ x, (∫ w, @colMass _ ((choiLocalStep L ht U).fin w) ((choiLocalStep L ht U).K w x) ∂choiRecords C) =
        choiMass C Set.univ x) := by
  obtain ⟨U⟩ := choi_columns_exist C
  exact ⟨U,choi_kraus_measurable U,choi_kraus_event U,choi_full_mass U⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (labs : ι → Lab n) (i : ι)
  [MeasurableSpace ((labs i).basis × Y)] [MeasurableSingletonClass ((labs i).basis × Y)]
  {B : ChoiMeasure Ω ((labs i).basis × Y)}

/-- Only the original outcome z is retained after summing over the
finite refinement. The integrability premise is on the continuations,
exactly as for Adaptive.measure. -/
theorem choi_adaptive_step (ht : ChoiTNI B) (U : ChoiColumns B)
    (ρ : Ω → (labs i).basis × Y → QState (OutSpace ι d))
    (out : ∀ z k, Adaptive ι n d
      (updateLab labs i (choiLocalStep (labs i) ht U) (z,k)) (ρ z k))
    (hint : ∀ T, Integrable (fun w => ρ w.1 w.2 T) (choiRecords B)) :
    Adaptive ι n d labs (mixOutputs (choiReference B) (fun z T => ∑ k, ρ z k T)) := by
  have h := Adaptive.measure (L := labs) i (choiLocalStep (labs i) ht U)
    (fun w => ρ w.1 w.2) (fun w => out w.1 w.2) hint
  have he : mixOutputs (choiRecords B) (fun w => ρ w.1 w.2) =
      mixOutputs (choiReference B) (fun z T => ∑ k, ρ z k T) := by
    funext T
    simp only [mixOutputs,choiRecords]
    rw [integral_prod _ (hint T)]
    simp_rw [integral_count]
  exact he ▸ h
end

end
end S7
