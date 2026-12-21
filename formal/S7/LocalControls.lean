module

public import S7.Correction

/-! The correction on each laboratory depends only on that laboratory's
index and the publicly announced bin. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {ι ν D : Type} [Fintype D] {r : ℕ}

theorem receivers_apply (U : Fin r → Register D ≃ₗᵢ[ℂ] Register D) (p : Fin r → D → ℂ)
    (h : ∀ k (x : Register D) z, U k x z = p k z * x z) (x : Register D) (z : D) :
    onReceivers U x z = (∏ k, p k z)*x z := by
  induction r generalizing x with
  | zero => simp [onReceivers]
  | succ r ih =>
    rw [onReceivers,LinearIsometryEquiv.trans_apply,
      ih _ (fun j => p j.succ) (fun j => h j.succ),h,Fin.prod_univ_succ]
    ring

variable [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} (R : Receivers i r) (a c : ν → ι → ℝ)

def senderPhase (i : ι) (a c : ν → ι → ℝ) (w : ν → Bit) (s : ν → Bit) :=
  ∏ t, (phasor (phaseVac i (a t) (c t) (w t)))⁻¹ *
    gate (phasor (phaseVac i (a t) (c t) (w t))) (s t)

def receiverPhase (i : ι) (a c : ν → ι → ℝ) (w : ν → Bit) (s : ν → Bit) :=
  ∏ t, gate (phasor (phaseVac i (a t) (c t) (w t))) (s t)

def localControls : Controls (ν → Bit) (DataSpace ι ν) r where
  send w := diagUnit (fun z => senderPhase i a c w (z i)) (fun z => by
    simp [senderPhase,norm_prod,phasor_unit,gate_unit])
  receive j w := diagUnit (fun z => receiverPhase i a c w (z (R.sites j))) (fun z => by
    simp [receiverPhase,norm_prod,gate_unit])

theorem recover_word (h : ∀ t, WeakMove i (a t) (c t)) (w : ν → Bit) :
    correct (localControls R a c) w (fun _ => w) (wordStateKet i a c w) = blockState c := by
  ext z
  let C := localControls R a c
  change onReceivers (fun j => C.receive j w) (C.send w (wordStateKet i a c w)) z = _
  rw [receivers_apply _ (fun j s => receiverPhase i a c w (s (R.sites j))) (fun _ _ _ => rfl)]
  change (∏ j, receiverPhase i a c w (z (R.sites j))) *
    (senderPhase i a c w (z i) * ∏ t, branchKet i (a t) (c t) (w t) (fun l => z l t)) =
    ∏ t, psi (c t) (fun l => z l t)
  unfold receiverPhase senderPhase
  rw [prod_comm,mul_left_comm,← mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun t _ => correct_symbol (h t) R (w t) (fun l => z l t)

end
end S7
