module

public import S7.LabelSpace

/-! The public measurement includes the discarded part of the alphabet.
Each unused word gets its own outcome. The sender and receivers prepare
fixed labels on these branches. The residual can be left untouched. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {B K T W H G : Type} [Fintype B] [Fintype K] [Fintype T] [Fintype W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem complete_of_norms [CompleteSpace H] [CompleteSpace G]
    (A : T → H →L[ℂ] G) (h : ∀ x, ∑ i, ‖A i x‖^2 = ‖x‖^2) :
    ∑ i, (adjoint (A i)).comp (A i) = 1 := by
  let U := ∑ i, (adjoint (A i)).comp (A i)
  have he : U.toLinearMap = (1 : H →L[ℂ] H).toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪U x,x⟫_ℂ = ⟪x,x⟫_ℂ
    simp only [U,sum_apply,sum_inner,comp_apply,adjoint_inner_left,inner_self_eq_norm_sq_to_K]
    exact_mod_cast h x
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

theorem vector_rescale (a : ℂ) (x : H) (M : H →L[ℂ] H) :
    vectorState (a • x) M = ‖a‖^2 * vectorState x M := by
  change (⟪M (a • x),a • x⟫_ℂ).re = ‖a‖^2*(⟪M x,x⟫_ℂ).re
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]

variable [FiniteDimensional ℂ H]
    (e : ((B × K) ⊕ T) ≃ W) (D : B → K → H →ₗᵢ[ℂ] G)
    (R : H →ₗᵢ[ℂ] BlocksOf K G)

def binMap (b : B) : BlocksOf W H →L[ℂ] BlocksOf K G :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun k => D b k (x (e (.inl (b,k)))))
    map_add' x y := by ext; simp
    map_smul' c x := by ext; simp }

def leftoverMap (t : T) : BlocksOf W H →L[ℂ] BlocksOf K G :=
  LinearMap.toContinuousLinearMap {
    toFun x := R (x (e (.inr t)))
    map_add' x y := by simp
    map_smul' c x := by simp }

variable [CompleteSpace G] [CompleteSpace H]

def binChannel : Channel (B ⊕ T) (BlocksOf W H) (BlocksOf K G) where
  K := Sum.elim (binMap e D) (leftoverMap e R)
  complete := by
    apply complete_of_norms
    intro x
    rw [PiLp.norm_sq_eq_of_L2 _ x,← e.sum_comp (fun w => ‖x w‖^2),
      Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
    congr 1
    · refine sum_congr rfl fun b _ => ?_
      rw [PiLp.norm_sq_eq_of_L2]
      exact sum_congr rfl fun k _ => by
        change ‖D b k (x _)‖^2 = _
        rw [LinearIsometry.norm_map]
    exact sum_congr rfl fun t _ => by
      change ‖R (x _)‖^2 = _
      rw [LinearIsometry.norm_map]

end
end S7
