module

public import S7.PaddedMaps
public import S7.Distinguished
public import S7.Receiver

/-! Lemma 8 for an arbitrary single-site pure instrument. The residual
identity is a vector equality for each complementary basis index. The same
linear isometry works for all such indices, also on a zero-probability row. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000

variable {r : ℕ} {X E : Type} [Fintype X] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  (M : Channel X Qubit E) (i : Fin r) (s : PhaseState (Fin r))

def localBorn (x : X) := ∑ z, ‖M.K x (slice i (phaseKet s) z)‖^2

theorem local_measurement (hr : 2 ≤ r) :
    ∃ y : X → PhaseState (Fin r),
      (∀ x, ∃ V : Qubit →ₗᵢ[ℂ] Register (BasisIdx E ⊕ Fin 2), ∀ z,
        padRegInl (toRegOp (M.K x) (slice i (phaseKet s) z)) =
          (↑(√(localBorn M i s x)):ℂ) • V (slice i (phaseKet (y x)) z)) ∧
      (∑ x, localBorn M i s x) = 1 ∧
      (∑ j ∈ univ.erase i, partyS univ s.a j) -
        (∑ x, localBorn M i s x * ∑ j ∈ univ.erase i, partyS univ (y x).a j) ≤
        ((r:ℝ)-1)*(potential univ s.a - ∑ x, localBorn M i s x*potential univ (y x).a) ∧
      (∑ x, localBorn M i s x*potential univ (y x).a) ≤ potential univ s.a := by
  obtain ⟨K,hK⟩ := channel_to_qr M
  have hgram (x) : (adjoint (toRegOp (M.K x))).comp (toRegOp (M.K x)) =
      (adjoint (triangular K.toTri x)).comp (triangular K.toTri x) :=
    (toRegOp_gram _).trans (hK x)
  choose V hV using fun x => gram_padded_isometry _ _ (hgram x)
  have hrow (x) (z) : padRegInl (toRegOp (M.K x) (slice i (phaseKet s) z)) =
      V x (slice i (atSite i (triangular K.toTri x) (phaseKet s)) z) := by
    rw [slice_at]
    exact congrArg (fun A => A (slice i (phaseKet s) z)) (hV x).symm
  have hprob (x) : localBorn M i s x = outProb K i s x := by
    have hnorm (z) : ‖M.K x (slice i (phaseKet s) z)‖ =
        ‖slice i (atSite i (triangular K.toTri x) (phaseKet s)) z‖ := by
      simpa [toRegOp] using congrArg norm (hrow x z)
    simp only [localBorn,hnorm,← qubits_slices_norm,branch_action,norm_smul,phase_unit,
      mul_one,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (outProb_nn _ _ _ _)]
  have hcard : 2 ≤ (univ : Finset (Fin r)).card := by simpa using hr
  simp only [hprob]
  refine ⟨advance K i s,?_,outProb_total K i s,?_,?_⟩
  · intro x
    refine ⟨V x,fun z => ?_⟩
    rw [hrow,branch_action,← map_smul]
    rfl
  · have h := branch_loss (aligned K s) hcard (mem_univ i) s.valid
    rw [card_univ,Fintype.card_fin] at h
    exact h
  exact potential_average (aligned K s) hcard (mem_univ i) s.valid

end
end S7
