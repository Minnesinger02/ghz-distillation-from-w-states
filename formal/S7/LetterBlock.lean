module

public import S7.LetterSpectrum
public import S7.MixedUnitary

/-! Single-sender letters, expressed after the local flag isometry. The finite
alphabet and local register need not be common across positions. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i : ι} {r : ℕ}

structure Letter (R : Receivers i r) where
  W : Type
  D : Type
  [fw : Fintype W]
  [dw : DecidableEq W]
  [nw : Nonempty W]
  [fd : Fintype D]
  [dd : DecidableEq D]
  two : 2 ≤ Fintype.card W
  x : W → Register (ι → D)
  unit : ∀ w, ‖x w‖ = 1
  φ : Register (ι → D)
  send : W → Gate D
  recv : Fin r → W → Gate D
  phase : ∀ w, onReceivers (fun j => atUnit (R.sites j) (recv j w)) (atUnit i (send w) (x w)) = φ

attribute [instance] Letter.fw Letter.dw Letter.nw Letter.fd Letter.dd

variable {ν : Type} [Fintype ν] [DecidableEq ν] {R : Receivers i r} (A : ν → Letter R)

abbrev Alphabet := ∀ t, (A t).W
abbrev Cell := ∀ t, (A t).D
abbrev Residual := Register (ι → Cell A)

def symbols := ∏ t, Fintype.card (A t).W

theorem alphabet_card : Fintype.card (Alphabet A) = symbols A := Fintype.card_pi

def Letter.spectrum (B : Letter R) (j : Fin r) :=
  (letter_flags (R.sites j) B.x B.unit).choose

def Letter.info (B : Letter R) (j : Fin r) := letterInfo (R.sites j) B.x / log 2

theorem spectrum_info (B : Letter R) (j : Fin r) :
    chiNat (B.spectrum j) = B.info j * log 2 := by
  rw [Letter.info,div_mul_cancel₀ _ log_two_pos.ne']
  exact (letter_flags (R.sites j) B.x B.unit).choose_spec.2.1

def mixedSpectrum (j : Fin r) :=
  mixedFlags (fun t => (A t).spectrum j) (fun _ => Fintype.card_fin _)

def letterWord (w : Alphabet A) : Residual A :=
  mixedKet (fun t => (A t).x (w t))

def letterTarget : Residual A := mixedKet (fun t => (A t).φ)

def letterControls : Controls (Alphabet A) (Residual A) r where
  send w := atUnit i (mixedUnit (fun t => (A t).send (w t)))
  receive j w := atUnit (R.sites j) (mixedUnit (fun t => (A t).recv j (w t)))

theorem word_correct (w : Alphabet A) :
    correct (letterControls A) w (fun _ => w) (letterWord A w) = letterTarget A := by
  simp only [correct,letterControls,letterWord,LinearIsometryEquiv.trans_apply,mixed_at]
  rw [mixed_receivers R.sites (fun t j => (A t).recv j (w t))]
  exact congrArg mixedKet (funext fun t => (A t).phase (w t))

def letterInput : JointInput (mixedSpectrum A) (Residual A →L[ℂ] Residual A) where
  lift j := siteHom (R.sites j)
  pos j := site_mono (R.sites j)
  commute j k hjk B C := site_commute (R.sites.injective.ne hjk) B C
  ρ w := vectorState (letterWord A w)
  mono _ := vector_mono _
  norm w := by rw [vector_one,letterWord,mixed_unit _ (fun t => (A t).unit (w t)),one_pow]
  marginal w j B := by
    change vectorState (letterWord A w) (atSite (R.sites j) B) = _
    rw [← reduce_trace,letterWord,mixed_marginal (R.sites j) _ (fun t => (A t).spectrum j) w
      (fun _ => Fintype.card_fin _)
      (fun t => (letter_flags (R.sites j) (A t).x (A t).unit).choose_spec.1 (w t)),spectral_tr]
    rfl

end
end S7
