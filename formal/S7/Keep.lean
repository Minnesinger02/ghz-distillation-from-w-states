module

public import S7.OneRound

/-! A channel lifted through existing coherent labels, using the same
Kraus index on every label. Measuring those labels would lose coherence. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {H G E Z Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype Z] [Fintype Y]

def serial (A : Channel Z H G) (B : Channel Y G E) : Channel (Z × Y) H E where
  K z := (B.K z.2).comp (A.K z.1)
  complete := by
    apply complete_of_norms
    intro x
    rw [Fintype.sum_prod_type]
    exact (sum_congr rfl fun i _ => channel_norm B (A.K i x)).trans (channel_norm A x)

theorem serial_eval (A : Channel Z H G) (B : Channel Y G E) (x : H) :
    vectorState x ∘ pull (serial A B) = (vectorState x ∘ pull A) ∘ pull B := by
  funext T
  simp only [Function.comp_apply,pull_vector,Fintype.sum_prod_type]
  rfl

def asChannel (J : H →ₗᵢ[ℂ] G) : Channel Unit H G where
  K _ := J.toContinuousLinearMap
  complete := complete_of_norms _ fun x => by simp

theorem asChannel_eval (J : H →ₗᵢ[ℂ] G) (x : H) :
    vectorState x ∘ pull (asChannel J) = vectorState (J x) := by
  funext T
  rw [Function.comp_apply,pull_vector,Fintype.sum_unique]
  rfl

variable [FiniteDimensional ℂ H]

def through (X : Type) [Fintype X] (D : Channel Z H G) :
    Channel Z (BlocksOf X H) (BlocksOf X G) where
  K z := LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun i => D.K z (x i)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  complete := by
    apply complete_of_norms
    intro x
    simp only [PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => channel_norm D (x i)

def keep (r m : ℕ) (D : Channel Z H G) :
    Channel Z (Labels r m H) (Labels r m G) :=
  through (Fin (2^m)) (through (Fin r → Fin (2^m)) D)

def addLabels (r m : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗᵢ[ℂ] Labels r m H where
  toFun := recoveredTarget (Fin (2^m)) r
  map_add' x y := by
    ext k o
    simp only [recoveredTarget,flagged,idealBlock,PiLp.add_apply,PiLp.smul_apply]
    split <;> simp
  map_smul' c x := by
    ext k o
    simp only [recoveredTarget,flagged,idealBlock,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp [smul_comm c]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖flagged (idealBlock r x : Fin (2^m) → _)‖^2 = _
    rw [flagged_norm]
    have he (k : Fin (2^m)) : ‖idealBlock r x k‖^2 = ‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [idealBlock,apply_ite]
    simp only [he,avg_const]

theorem keep_apply (r m : ℕ) (D : Channel Z H G) (z : Z) (x : H) :
    (keep r m D).K z (addLabels r m H x) = addLabels r m G (D.K z x) := by
  ext k o
  change D.K z (recoveredTarget (Fin (2^m)) r x k o) =
    recoveredTarget (Fin (2^m)) r (D.K z x) k o
  simp only [recoveredTarget,flagged,idealBlock,PiLp.smul_apply,map_smul]
  split <;> simp

theorem keep_close (r m : ℕ) (D : Channel Z H G) {x : H} {y : G} {ε : ℝ}
    (h : Close (vectorState x ∘ pull D) (vectorState y) ε) :
    Close (vectorState (addLabels r m H x) ∘ pull (keep r m D))
      (vectorState (addLabels r m G y)) ε := by
  have hh := close_channel (asChannel (addLabels r m G)) h
  rw [asChannel_eval] at hh
  have he : vectorState (addLabels r m H x) ∘ pull (keep r m D) =
      (vectorState x ∘ pull D) ∘ pull (asChannel (addLabels r m G)) := by
    funext T
    simp only [Function.comp_apply,pull_vector,keep_apply,Fintype.sum_unique]
    rfl
  rwa [he]

end
end S7
