module

public import S7.LocalBranch

/-! Compile a placement into an actual broadcast with local matrices.
There is no assumption that the receiver outputs agree with the sender. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {ι ν Z : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype Z] {i : ι} {r m : ℕ}

def OneRoundAction (R : Receivers i r)
    (A : Channel Z (DataSpace ι ν) (Labels r m (DataSpace ι ν))) :=
  ∃ L : Z → ι → Digit m → GateBank ν, OneMessage i (fun z j => packLabel (L z j)) ∧
    ∀ (z : Z) (p : Stripe ι m) (x : ι → Register (Bank ν)),
    A.K z (tensorKet x) (p i) (fun j => p (R.sites j)) =
      tensorKet (fun j => L z j (p j) (x j))

theorem placed_action {R : Receivers i r} {A : RoundMap ι ν r m}
    (hA : Placed R A) : OneRoundAction R A := by
  obtain ⟨a,c,h,F,hf,B,⟨u,e,hu,k,L,hp,hn,hB⟩,rfl⟩ := hA
  subst B
  let U := senderBranches i a c e k
  let V := decoderBranches i a c e k L
  let M := fun z => (labelOwners R _).symm (U z,V z)
  have hU (z) : M z i = U z :=
    congrArg Prod.fst ((labelOwners R _).apply_symm_apply (U z,V z))
  have hV (z j) : M z (R.sites j) = V z j :=
    congrFun (congrArg Prod.snd ((labelOwners R _).apply_symm_apply (U z,V z))) j
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · simp_rw [hU]
    exact sender_complete i a c h e k
  · intro z j hj x
    obtain ⟨l,rfl⟩ := R.all j hj
    dsimp only
    rw [hV]
    exact decoder_isometric i a c e k L hp hn z l x
  intro z p x
  ext s
  change _ = ∏ j, M z j (p j) (x j) (s j)
  rw [product_roles R,hU]
  simp_rw [hV]
  cases z with
  | inl b =>
    let v := fun j => u (b,j)
    let o := fun j => p (R.sites j)
    change decodeBlock (wInput R h F hf) (L b)
      (fun out => correct (localControls R a c) (v (p i)) (fun j => v (out j))) (hp b) (hn b)
      (senderMap h (tensorKet x) (e (.inl (b,p i)))) o s =
      sendGate i a c (e (.inl (b,p i))) (x i) (s i) *
        ∏ j, receiveGate i a c (e (.inl (b,o j))) (L b j (o j)) (x (R.sites j)) (s (R.sites j))
    simp_rw [hu]
    exact decoded_entry R h F hf v (L b) (hp b) (hn b) x (p i) o s
  | inr t =>
    exact leftover_entry R h (e (.inr t)) k (p i) (fun j => p (R.sites j)) x s

end
end S7
