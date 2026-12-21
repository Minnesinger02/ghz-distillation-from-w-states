module

public import S7.LocalControls

/-! One executable round on the actual data space. Its structural
certificate fixes the local flag isometry, public bin measurement,
coherent receiver decoding and label-dependent product corrections.
The certificate contains no fidelity or rate requirement. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def afterEmbedding {Z H G E : Type} [Fintype Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : H →ₗᵢ[ℂ] G) (D : Channel Z G E) : Channel Z H E where
  K z := (D.K z).comp J.toContinuousLinearMap
  complete := by
    apply complete_of_norms
    intro x
    exact (channel_norm D (J x)).trans (by rw [LinearIsometry.norm_map])

theorem embed_eval {Z H G E : Type} [Fintype Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : H →ₗᵢ[ℂ] G) (D : Channel Z G E) (x : H) :
    vectorState x ∘ pull (afterEmbedding J D) = vectorState (J x) ∘ pull D := by
  funext T
  rw [Function.comp_apply,Function.comp_apply,pull_vector,pull_vector]
  rfl

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {a c : ν → ι → ℝ} {r m : ℕ} {i : ι} {ε : ℝ}

abbrev Messages (ν : Type) [Fintype ν] [DecidableEq ν] (m : ℕ) :=
  Transcript (ν → Bit) (2^m)

abbrev Labels (r m : ℕ) (H : Type) [NormedAddCommGroup H] :=
  Recovered (Fin (2^m)) r H

abbrev RoundMap (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] (r m : ℕ) :=
  Channel (Messages ν m) (DataSpace ι ν) (Labels r m (DataSpace ι ν))

def wInput (R : Receivers i r) (h : ∀ t, WeakMove i (a t) (c t))
    (F : Fin r → ν → QFlags) (hf : ∀ j t, MatchesMove i (R.sites j) (a t) (c t) (F j t)) :=
  localInput R.sites (fun t => branchKet i (a t) (c t)) F rfl
    (fun t => branch_unit (h t)) (fun j t => (hf j t).actual)

inductive LocalRound (a c : ν → ι → ℝ) (r m : ℕ) : RoundMap ι ν r m → Prop where
  | make {i : ι} (R : Receivers i r) (h : ∀ t, WeakMove i (a t) (c t))
    (F : Fin r → ν → QFlags) (hf : ∀ j t, MatchesMove i (R.sites j) (a t) (c t) (F j t))
    (B : Broadcast (ν → Bit) (DataSpace ι ν) r (2^m))
    (hb : UsesBins (wInput R h F hf) (localControls R a c) B) :
    LocalRound a c r m (afterEmbedding (senderMap h) B)

def RoundAchieves (a c : ν → ι → ℝ) (r m : ℕ) (ε : ℝ) :=
  ∃ D : RoundMap ι ν r m, LocalRound a c r m D ∧
    Close (vectorState (blockState a) ∘ pull D)
      (vectorState (recoveredTarget (Fin (2^m)) r (blockState c))) ε

theorem execute_code (R : Receivers i r) (h : ∀ t, WeakMove i (a t) (c t))
    (F : Fin r → ν → QFlags) (hf : ∀ j t, MatchesMove i (R.sites j) (a t) (c t) (F j t))
    (he : HasCode (wInput R h F hf) (2^m) ε) :
    RoundAchieves a c r m ε := by
  obtain ⟨B,hb,hh⟩ := broadcast_close (wordStateKet i a c) (blockState c)
    (localControls R a c) (I:=wInput R h F hf) (fun _ => rfl)
    (recover_word R a c h) (by positivity) he
  refine ⟨_,LocalRound.make R h F hf B hb,?_⟩
  rw [embed_eval,sender_eval]
  exact hh

end
end S7
