module

public import S7.TensorOp

/-! The coherent flag is a genuine isometry on the entire input space,
including superpositions across all copies. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {a c : ν → ι → ℝ}

abbrev DataSpace (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] :=
  Register (ι → ν → Bit)

omit [DecidableEq ι] in
theorem word_norm_all (h : ∀ t, WeakMove i (a t) (c t)) (x : Register (ν → Bit)) :
    ∑ w, ‖blockOp i a c w x‖^2 = (Fintype.card (ν → Bit):ℝ)*‖x‖^2 := by
  have ht := congrArg (fun A : Register (ν → Bit) →L[ℂ] Register (ν → Bit) =>
    ⟪x,A x⟫_ℂ) (word_complete h)
  simp only [sum_apply,inner_sum,adjoint_inner_right,comp_apply,smul_apply,
    inner_smul_right,inner_self_eq_norm_sq_to_K] at ht
  have hh : (⟪x,x⟫_ℂ : ℂ) = (‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
  change (∑ w, (‖blockOp i a c w x‖:ℂ)^2) = (Fintype.card (ν → Bit):ℂ)*⟪x,x⟫_ℂ at ht
  rw [hh] at ht
  exact_mod_cast ht

theorem slices_norm (i : ι) (x : DataSpace ι ν) : ‖x‖^2 = ∑ z, ‖slice i x z‖^2 := by
  have ht := slice_inner i x x
  simp only [inner_self_eq_norm_sq_to_K] at ht
  exact_mod_cast ht

def senderMap (h : ∀ t, WeakMove i (a t) (c t)) :
    DataSpace ι ν →ₗᵢ[ℂ] BlocksOf (ν → Bit) (DataSpace ι ν) where
  toFun x := flagged (fun w => atSite i (blockOp i a c w) x)
  map_add' x y := by ext w z; simp [flagged]
  map_smul' r x := by ext w z; simp [flagged,mul_left_comm]
  norm_map' x := by
    change ‖flagged (fun w => atSite i (blockOp i a c w) x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),flagged_norm,avg]
    have hp : (Fintype.card (ν → Bit):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp_rw [fun w => slices_norm i (atSite i (blockOp i a c w) x),slice_at]
    rw [sum_comm]
    simp only [word_norm_all h,← mul_sum,← slices_norm,mul_div_cancel_left₀ _ hp]

def blockState (a : ν → ι → ℝ) : DataSpace ι ν := collectKet fun t => psi (a t)

def wordStateKet (i : ι) (a c : ν → ι → ℝ) (w : ν → Bit) : DataSpace ι ν :=
  collectKet fun t => branchKet i (a t) (c t) (w t)

theorem sender_eval (h : ∀ t, WeakMove i (a t) (c t)) :
    senderMap h (blockState a) = flagged (wordStateKet i a c) := by
  change flagged (fun w => atSite i (blockOp i a c w) (blockState a)) = _
  unfold blockState blockOp wordStateKet
  simp only [block_at,fun t => weak_action (h t)]

theorem block_unit (a : ν → ι → ℝ) (ha : ∀ t, Valid univ (a t)) : ‖blockState a‖ = 1 :=
  collect_unit _ fun t => psi_unit (ha t)

end
end S7
