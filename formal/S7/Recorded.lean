module

public import S7.Holevo

/-! A Kraus instrument with its classical outcome retained as an
orthogonal register. Both the channel and its entropy are constructed. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H G I J X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]

abbrev BlocksOf (X G : Type) [Fintype X] [NormedAddCommGroup G] :=
  PiLp 2 (fun _ : X => G)

def slot (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] (x : X) :
    G →ₗᵢ[ℂ] BlocksOf X G where
  toFun v := PiLp.single 2 x v
  map_add' _ _ := PiLp.single_add _ _
  map_smul' a v := by
    ext j
    simp only [PiLp.single_apply,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp
  norm_map' v := PiLp.norm_single 2 (fun _ : X => G) x v

def cq (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : X → EigenData G J) :
    EigenData (BlocksOf X G) (Σ _ : X, J) where
  e := Pi.orthonormalBasis (fun x => (P x).e)
  p := fun i => w i.1 * (P i.1).p i.2
  nn i := mul_nonneg (hw i.1) ((P i.1).nn _)

def shannon {Y : Type} [Fintype Y] (w : Y → ℝ) := ∑ y, negMulLog (w y)

omit [DecidableEq X] in
theorem cq_entropy (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : X → EigenData G J)
    (hn : ∀ x, obs (P x) 1 = 1) :
    vEntropy (cq w hw P) = shannon w + ∑ x, w x*vEntropy (P x) := by
  simp only [obs_one] at hn
  rw [vEntropy,Fintype.sum_sigma]
  simp only [cq,negMulLog_mul,sum_add_distrib,← sum_mul,hn,one_mul,
    ← mul_sum,vEntropy,shannon]

variable [CompleteSpace H] [CompleteSpace G]

def record (D : Channel X H G) : Channel X H (BlocksOf X G) where
  K x := (slot G x).toContinuousLinearMap.comp (D.K x)
  complete := by
    refine (sum_congr rfl ?_).trans D.complete
    intro x _
    rw [adjoint_comp,comp_assoc,← comp_assoc (adjoint (slot G x).toContinuousLinearMap),
      LinearIsometry.adjoint_comp_self]
    rfl

def restrictOp (x : X) (T : BlocksOf X G →L[ℂ] BlocksOf X G) :=
  (adjoint (slot G x).toContinuousLinearMap).comp (T.comp (slot G x).toContinuousLinearMap)

theorem cq_obs (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : X → EigenData G J)
    (T : BlocksOf X G →L[ℂ] BlocksOf X G) :
    obs (cq w hw P) T = ∑ x, w x*obs (P x) (restrictOp x T) := by
  rw [obs,Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  rw [obs,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (cq w hw P).e ⟨x,j⟩ = slot G x ((P x).e j) :=
    Pi.orthonormalBasis_apply (fun x => (P x).e) ⟨x,j⟩
  rw [he]
  change w x*(P x).p j*_ = w x*((P x).p j*(⟪adjoint (slot G x).toContinuousLinearMap
    (T (slot G x ((P x).e j))), (P x).e j⟫_ℂ).re)
  rw [adjoint_inner_left,mul_assoc]; rfl

omit [DecidableEq X] [CompleteSpace H] in
theorem obs_sum (P : EigenData H I) (T : X → H →L[ℂ] H) :
    obs P (∑ x, T x) = ∑ x, obs P (T x) := by
  simp only [obs,map_sum,mul_sum]; rw [sum_comm]

def splitsAs (D : Channel X H G) (P : EigenData H I) (w : X → ℝ)
    (U : X → EigenData G J) :=
  ∀ x T, w x * obs (U x) T =
    obs P ((adjoint (D.K x)).comp (T.comp (D.K x)))

theorem recorded_output {D : Channel X H G} {P : EigenData H I}
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {U : X → EigenData G J} (h : splitsAs D P w U) :
    obs (cq w hw U) = obs P ∘ pull (record D) := by
  funext T
  rw [cq_obs,Function.comp_apply,pull,obs_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [h]
  simp only [restrictOp,record,adjoint_comp,comp_assoc]

end
end S7
