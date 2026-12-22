module

public import S7.MixedArrays
public import S7.LocalBranch

/-! Local controls on variable-size letters. The entire product correction
includes each branch phase. No measurement of the decoded label is used. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512

abbrev Gate (D : Type) [Fintype D] := Register D ≃ₗᵢ[ℂ] Register D

variable {ι ν X : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype X]
    {D : ν → Type} [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)] {r : ℕ}

theorem site_slices_norm (i : ι) (x : Register (ι → X)) : ‖x‖^2 = ∑ z, ‖slice i x z‖^2 := by
  have h := slice_inner i x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

def atUnit (i : ι) (U : Gate X) : Gate (ι → X) :=
  let A := atSite i U.toLinearIsometry.toContinuousLinearMap
  let E : Register (ι → X) →ₗᵢ[ℂ] Register (ι → X) := {
    toLinearMap := A.toLinearMap
    norm_map' x := by
      change ‖atSite i U.toLinearIsometry.toContinuousLinearMap x‖ = _
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),site_slices_norm i,site_slices_norm i x]
      refine sum_congr rfl fun z _ => ?_
      rw [slice_at]
      exact congrArg (fun t : ℝ => t^2) (U.norm_map (slice i x z)) }
  E.toLinearIsometryEquiv rfl

def mixedUnit (U : ∀ t, Gate (D t)) : Gate (∀ t, D t) :=
  let A := piTensorChannel (α:=D) (β:=D) (Z:=fun _ => Unit)
    (fun t => asChannel (U t).toLinearIsometry)
  let E : Register (∀ t, D t) →ₗᵢ[ℂ] Register (∀ t, D t) := {
    toLinearMap := (A.K default).toLinearMap
    norm_map' x := by
      have h := channel_norm A x
      rw [Fintype.sum_unique] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  E.toLinearIsometryEquiv rfl

theorem mixed_action (U : ∀ t, Gate (D t)) (x : ∀ t, Register (D t)) :
    mixedUnit U (piTensorKet x) = piTensorKet (fun t => U t (x t)) :=
  piOp_ket (α:=D) (β:=D) (fun t => (U t).toLinearIsometry.toContinuousLinearMap) x

theorem mixed_at (i : ι) (U : ∀ t, Gate (D t)) (x : ∀ t, Register (ι → D t)) :
    atUnit i (mixedUnit U) (mixedKet x) = mixedKet (fun t => atUnit i (U t) (x t)) := by
  suffices ∀ s, slice i (atUnit i (mixedUnit U) (mixedKet x)) s =
      slice i (mixedKet (fun t => atUnit i (U t) (x t))) s by
    ext z
    let e := Equiv.funSplitAt i (∀ t, D t)
    have hh := congrArg (fun v : Register (∀ t, D t) => v (e z).1) (this (e z).2)
    simpa only [slice,e,Prod.mk.eta,Equiv.symm_apply_apply] using hh
  intro s
  change slice i (atSite i (mixedUnit U).toLinearIsometry.toContinuousLinearMap
    (mixedKet x)) s = slice i (mixedKet
      (fun t => atSite i (U t).toLinearIsometry.toContinuousLinearMap (x t))) s
  simp only [slice_at,mixed_slice]
  exact mixed_action U _

theorem mixed_receivers (s : Fin r → ι) (U : ∀ t, Fin r → Gate (D t))
    (x : ∀ t, Register (ι → D t)) :
    onReceivers (fun j => atUnit (s j) (mixedUnit (fun t => U t j))) (mixedKet x) =
      mixedKet (fun t => onReceivers (fun j => atUnit (s j) (U t j)) (x t)) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    simp only [onReceivers,LinearIsometryEquiv.trans_apply,mixed_at]
    exact ih (fun j => s j.succ) (fun t j => U t j.succ) _

end
end S7
