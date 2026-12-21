module

public import S7.Recorded
public import S7.Blocks

/-! A flag is an orthogonal sum of copies of the residual Hilbert space.
The nested sum keeps the sender's label and every receiver's label. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {K H : Type} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def flagged (x : K → H) : BlocksOf K H :=
  (↑(√(Fintype.card K : ℝ)) : ℂ)⁻¹ • WithLp.toLp 2 x

theorem flagged_norm (x : K → H) :
    ‖flagged x‖^2 = avg (fun i => ‖x i‖^2) := by
  rw [flagged,norm_smul,mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    inv_pow,sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2,avg,div_eq_inv_mul]

theorem flagged_unit [Nonempty K] (x : K → H) (hx : ∀ i, ‖x i‖ = 1) :
    ‖flagged x‖ = 1 := by
  have hp : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := flagged_norm x
  simp only [hx,one_pow,avg,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self hp.ne'] at h
  nlinarith [norm_nonneg (flagged x)]

theorem flagged_gap (x y : K → H) :
    ‖flagged x - flagged y‖ = √(avg fun i => ‖x i - y i‖^2) := by
  have he : flagged x - flagged y = flagged (fun i => x i-y i) := by
    unfold flagged
    rw [← smul_sub]
    rfl
  rw [he,← flagged_norm (fun i => x i-y i),sqrt_sq (norm_nonneg _)]

variable {r : ℕ} [DecidableEq K]

abbrev Recovered (K : Type) [Fintype K] (r : ℕ) (H : Type) [NormedAddCommGroup H] :=
  BlocksOf K (BlocksOf (Fin r → K) H)

def idealBlock (r : ℕ) (φ : H) (k : K) : BlocksOf (Fin r → K) H :=
  WithLp.toLp 2 (fun out => if out = (fun _ => k) then φ else 0)

def recoveredTarget (K : Type) [Fintype K] [DecidableEq K] (r : ℕ) (φ : H) : Recovered K r H :=
  flagged (idealBlock r φ)

theorem recovered_unit [Nonempty K] (r : ℕ) {φ : H} (hφ : ‖φ‖ = 1) :
    ‖recoveredTarget K r φ‖ = 1 := by
  refine flagged_unit _ fun k => ?_
  have he : idealBlock r φ k = slot H (fun _ : Fin r => k) φ := by
    ext i
    simp [idealBlock,slot,PiLp.single_apply]
  rw [he,LinearIsometry.norm_map,hφ]

variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [CompleteSpace H] [Fintype W] {n m : ℕ} {F : Fin r → Flags W E n m}

def decodeBlock (I : JointInput F (H →L[ℂ] H)) (L : Fin r → K → (E →L[ℂ] E))
    (U : (Fin r → K) → H ≃ₗᵢ[ℂ] H) (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1) :
    H →ₗᵢ[ℂ] BlocksOf (Fin r → K) H where
  toFun x := WithLp.toLp 2 (fun out => U out (branchOp I L out x))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
    change ∑ o, ‖U o (branchOp I L o x)‖^2 = ‖x‖^2
    have hi := congrArg (vectorState x) (branch_complete I L hp hn)
    simpa only [map_sum,vector_norm,vector_one,LinearIsometryEquiv.norm_map] using hi

theorem label_distance [Nonempty K] (I : JointInput F (H →L[ℂ] H)) (u : K → W)
    (L : Fin r → K → (E →L[ℂ] E)) (x : K → H) (φ : H)
    (U : K → (Fin r → K) → H ≃ₗᵢ[ℂ] H)
    (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1)
    (hv : ∀ k, I.ρ (u k) = vectorState (x k)) (hc : ∀ k, U k (fun _ => k) (x k) = φ) :
    ‖flagged (fun k => decodeBlock I L (U k) hp hn (x k)) - recoveredTarget K r φ‖ =
      coherentError I L u := by
  rw [recoveredTarget,flagged_gap]
  simp only [PiLp.norm_sq_eq_of_L2,PiLp.sub_apply]
  exact residual_distance I u L x φ U hp hn hv hc

end
end S7
