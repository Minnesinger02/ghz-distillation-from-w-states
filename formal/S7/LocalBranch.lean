module

public import S7.LocalGates

/-! A full bin and a leftover word give the coefficients of the same
one-broadcast construction. No receiver sees another receiver's index. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {ι ν K : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    [Fintype K] [DecidableEq K] {i : ι} {r : ℕ} {a c : ν → ι → ℝ}
    (R : Receivers i r) (h : ∀ t, WeakMove i (a t) (c t)) (F : Fin r → ν → QFlags)
    (hf : ∀ j t, MatchesMove i (R.sites j) (a t) (c t) (F j t))

theorem corrected_entry (w : Bank ν) (u : Fin r → Bank ν) (x : DataSpace ι ν)
    (z : Config ι ν) :
    correct (localControls R a c) w u x z =
      (∏ j, receiverPhase i a c (u j) (z (R.sites j))) *
        (senderPhase i a c w (z i) * x z) := by
  let C := localControls R a c
  change onReceivers (fun j => C.receive j (u j)) (C.send w x) z = _
  rw [receivers_apply _ (fun j (s : Config ι ν) => receiverPhase i a c (u j) (s (R.sites j)))
    (fun _ _ _ => rfl)]
  rfl

theorem flag_entry (w : Bank ν) (x : ι → Register (Bank ν)) :
    senderMap h (tensorKet x) w = atSite i
      (flagScale ν • blockOp i a c w) (tensorKet x) := by
  ext z
  change flagScale ν * _ = _
  rw [atSite_apply]
  rfl

omit [DecidableEq K] in
theorem decoded_entry (u : K → Bank ν)
    (L : Fin r → K → Register (Bank ν) →L[ℂ] Register (Bank ν))
    (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1)
    (x : ι → Register (Bank ν)) (k : K) (o : Fin r → K) (z : Config ι ν) :
    decodeBlock (wInput R h F hf) L
      (fun out => correct (localControls R a c) (u k) (fun j => u (out j))) hp hn
      (senderMap h (tensorKet x) (u k)) o z =
    sendGate i a c (u k) (x i) (z i) *
      ∏ j, receiveGate i a c (u (o j)) (L j (o j)) (x (R.sites j)) (z (R.sites j)) := by
  rw [flag_entry]
  let T := fun j => CFC.sqrt (L j (o j))
  let A := flagScale ν • blockOp i a c (u k)
  change correct (localControls R a c) (u k) (fun j => u (o j))
    (seqOp r (fun j => atSite (R.sites j) (T j)) (atSite i A (tensorKet x))) z = _
  rw [corrected_entry,sites_after_sender]
  change _ = (senderPhase i a c (u k) (z i) * (A (x i) (z i))) *
    ∏ j, receiverPhase i a c (u (o j)) (z (R.sites j)) * T j (x (R.sites j)) (z (R.sites j))
  rw [prod_mul_distrib]
  ring

theorem leftover_entry (w : Bank ν) (k l : K) (o : Fin r → K)
    (x : ι → Register (Bank ν)) (z : Config ι ν) :
    (slot (BlocksOf (Fin r → K) (DataSpace ι ν)) k).comp
      (slot (DataSpace ι ν) (fun _ : Fin r => k)) (senderMap h (tensorKet x) w) l o z =
    atLabel k (uncorrected i a c w) l (x i) (z i) *
      ∏ j, atLabel k (LinearMap.id : GateBank ν) (o j) (x (R.sites j)) (z (R.sites j)) := by
  rw [flag_entry,site_tensor]
  change (PiLp.single 2 k (PiLp.single 2 (fun _ : Fin r => k)
    (tensorKet (Function.update x i ((flagScale ν • blockOp i a c w) (x i))))) :
    Recovered K r (DataSpace ι ν)) l o z = _
  rw [PiLp.single_apply]
  by_cases hl : l = k
  · subst l
    by_cases ho : o = fun _ => k
    · subst o
      simp only [ite_true,atLabel,LinearMap.id_apply,PiLp.single_apply]
      change (∏ j, Function.update x i ((flagScale ν • blockOp i a c w) (x i)) j (z j)) = _
      rw [product_roles R,Function.update_self]
      congr 1
      exact prod_congr rfl fun j _ => by rw [Function.update_of_ne (R.other j)]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ho
    rw [prod_eq_zero (mem_univ j) (by simp [atLabel,show o j ≠ k from hj])]
    simp [ho]
  simp [hl,atLabel]

end
end S7
