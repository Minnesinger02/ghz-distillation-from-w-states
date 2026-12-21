module

public import S7.WeakAction

/-! The tensor product of local matrices and the single-site action of
a whole block of instruments. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {ν D ι : Type} [Fintype ν] [DecidableEq ν] [Fintype D] [DecidableEq D]
  [Fintype ι] [DecidableEq ι]

def tensorOp (T : ν → Register D →L[ℂ] Register D) :
    Register (ν → D) →L[ℂ] Register (ν → D) :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun z => ∑ y, x y * ∏ t, T t (EuclideanSpace.single (y t) 1) (z t)
    map_add' x y := by ext; simp [add_mul,sum_add_distrib]
    map_smul' c x := by ext; simp [mul_assoc,mul_sum] }

theorem tensor_apply (T : ν → Register D →L[ℂ] Register D) (x : ν → Register D) :
    tensorOp T (tensorKet x) = tensorKet (fun i => T i (x i)) := by
  ext z
  change (∑ y : ν → D, (∏ t, x t (y t)) * ∏ t, T t (EuclideanSpace.single (y t) 1) (z t)) =
    ∏ t, T t (x t) (z t)
  conv_rhs => arg 2; ext t; rw [array_component]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem block_at (i : ι) (T : ν → Register D →L[ℂ] Register D) (x : ν → Register (ι → D)) :
    atSite i (tensorOp T) (collectKet x) = collectKet (fun t => atSite i (T t) (x t)) := by
  suffices ∀ s, slice i (atSite i (tensorOp T) (collectKet x)) s =
      slice i (collectKet (fun t => atSite i (T t) (x t))) s by
    ext z
    let e := Equiv.funSplitAt i (ν → D)
    have hh := congrArg (fun v : Register (ν → D) => v (e z).1) (this (e z).2)
    simpa only [slice,e,Prod.mk.eta,Equiv.symm_apply_apply] using hh
  intro s
  simp only [slice_at,collected_slice,tensor_apply]

variable {a c : ν → ι → ℝ} {i : ι}

def blockOp (i : ι) (a c : ν → ι → ℝ) (w : ν → Bit) :=
  tensorOp fun t => weakOp i (a t) (c t) (w t)

omit [DecidableEq ι] in
theorem word_inner (h : ∀ t, WeakMove i (a t) (c t)) (x y : ν → Qubit) :
    ∑ w, ⟪blockOp i a c w (tensorKet x),blockOp i a c w (tensorKet y)⟫_ℂ =
      (Fintype.card (ν → Bit) : ℂ) * ⟪tensorKet x,tensorKet y⟫_ℂ := by
  simp only [blockOp,tensor_apply,tensor_inner]
  rw [← Fintype.prod_sum (fun t b =>
    ⟪weakOp i (a t) (c t) b (x t),weakOp i (a t) (c t) b (y t)⟫_ℂ)]
  simp only [fun t => weak_inner (h t) (x t) (y t),prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fun,Bit,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]

omit [DecidableEq ι] in
theorem word_complete (h : ∀ t, WeakMove i (a t) (c t)) :
    ∑ w, (adjoint (blockOp i a c w)).comp (blockOp i a c w) =
      (Fintype.card (ν → Bit) : ℂ) • (1 : Register (ν → Bit) →L[ℂ] Register (ν → Bit)) := by
  let B := tensorBasis (fun _ : ν => EuclideanSpace.basisFun Bit ℂ) rfl
  let A := ∑ w, (adjoint (blockOp i a c w)).comp (blockOp i a c w)
  apply ContinuousLinearMap.coe_injective
  refine B.toBasis.ext fun j => ext_inner_left_basis B.toBasis fun k => ?_
  change ⟪B k,A (B j)⟫_ℂ = ⟪B k,(Fintype.card (ν → Bit):ℂ) • B j⟫_ℂ
  simp only [A, B,tensor_basis_apply,sum_apply,inner_sum,comp_apply,adjoint_inner_right,
    inner_smul_right]
  exact word_inner h _ _

end
end S7
