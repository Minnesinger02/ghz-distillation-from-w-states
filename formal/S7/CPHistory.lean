module

public import S7.CPRefinement
public import S7.ModelInterval

/-! Appendix E. A history may specify each local operation by its CP
event maps. The upper bound allows the continuation to see the refining
label as well. Ignoring that label is permitted. Inputs need not be
separable across laboratories. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d p : ℕ}

inductive CPHistory (ι : Type) [Fintype ι] [DecidableEq ι] (n d : ℕ) :
    (ι → Lab n) → QState (OutSpace ι d) → Prop where
  | finish (A : Rows ι n d) : CPHistory ι n d (labOut A) (vectorState (resultKet A))
  | reject (L : ι → Lab n) : CPHistory ι n d L 0
  | measure {Ω Y : Type} [MeasurableSpace Ω] [Fintype Y]
      {L : ι → Lab n} (i : ι) [DecidableEq (L i).basis]
      [MeasurableSpace ((L i).basis × Y)] [MeasurableSingletonClass ((L i).basis × Y)]
      (P : CPMeasure Ω (L i).basis Y)
      (ρ : Ω → (L i).basis × Y → QState (OutSpace ι d))
      (out : ∀ z k, CPHistory ι n d
        (updateLab L i (choiLocalStep (L i) (cp_choi_tni P) (cpColumns P)) (z,k)) (ρ z k))
      (hint : ∀ T, Integrable (fun w => ρ w.1 w.2 T) (choiRecords (cpChoi P))) :
      CPHistory ι n d L (mixOutputs (choiReference (cpChoi P)) (fun z T => ∑ k, ρ z k T))

theorem cp_history_adaptive {L : ι → Lab n} {ρ : QState (OutSpace ι d)}
    (h : CPHistory ι n d L ρ) : Adaptive ι n d L ρ := by
  induction h with
  | finish A => exact .finish A
  | reject L => exact .reject L
  | measure i P σ _ hint ih =>
    exact choi_adaptive_step _ i (cp_choi_tni P) (cpColumns P) σ ih hint

theorem cp_history_overlap (hr : 3 ≤ Fintype.card ι) (hd : 0 < d)
    {ρ : QState (OutSpace ι d)}
    (h : CPHistory ι n d (fun _ => labIn n) ρ) (hp : 0 < ρ 1) :
    ρ 1 * (ρ (targetTest ι d)/ρ 1)^(Fintype.card ι-1) ≤
      (Fintype.card ι:ℝ)^n / (d:ℝ)^(Fintype.card ι-1) :=
  adaptive_overlap hr hd (cp_history_adaptive h) hp

/-- For the rate upper bound it suffices to use the larger class
allowing a trace-nonincreasing history with unit mass on this input.
The lower bound uses only full-space trace-preserving local plans. -/
def cpOutput (p n m : ℕ) (ε : ℝ) :=
  (∃ k, GHZProtocol (inputW p n) k m ε) ∨
    ∃ (A : OutSpace (Fin p) (2^m) →L[ℂ] OutSpace (Fin p) (2^m)) (h : 0 ≤ A),
      CPHistory (Fin p) n (2^m) (fun _ => labIn n) (trState A) ∧
        trState A 1 = 1 ∧ ghzError A h ≤ ε

theorem cp_model_interval (hp : 3 ≤ p) :
    rate p ≤ sSup (modelRates (cpOutput p)) ∧ sSup (modelRates (cpOutput p)) ≤ cap p := by
  refine model_interval hp _ (fun _ k _ _ h => Or.inl ⟨k,h⟩) ?_
  rintro n m ε (⟨k,h⟩|⟨A,ha,h,ht,he⟩)
  · exact Or.inl (finite_output_product h)
  · exact Or.inr ⟨A,ha,cp_history_adaptive h,ht,he⟩

end
end S7
