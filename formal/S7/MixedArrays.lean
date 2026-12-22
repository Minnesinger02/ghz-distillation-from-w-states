module

public import S7.MixedLaw
public import S7.LocalData

/-! Local marginals of the tensor of a heterogeneous sequence of letters. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {D : ν → Type} [∀ t, Fintype (D t)]

def mixedKet (x : ∀ t, Register (ι → D t)) : Register (ι → ∀ t, D t) :=
  WithLp.toLp 2 (fun z => ∏ t, x t (fun i => z i t))

def flipMixed (ι ν : Type) (D : ν → Type) : (ι → ∀ t, D t) ≃ (∀ t, ι → D t) where
  toFun z t i := z i t
  invFun z i t := z t i
  left_inv _ := rfl
  right_inv _ := rfl

theorem mixed_unit (x : ∀ t, Register (ι → D t)) (hx : ∀ t, ‖x t‖ = 1) :
    ‖mixedKet x‖ = 1 := by
  have h := piTensor_unit x hx
  have he : ‖mixedKet x‖^2 = ‖piTensorKet x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact (flipMixed ι ν D).sum_comp (fun z => ‖piTensorKet x z‖^2)
  rw [h,one_pow] at he
  nlinarith [norm_nonneg (mixedKet x)]

theorem mixed_slice (i : ι) (x : ∀ t, Register (ι → D t)) (z : Rest i (∀ t, D t)) :
    slice i (mixedKet x) z = piTensorKet (fun t => slice i (x t) (fun j => z j t)) := by
  ext a
  change (∏ t, x t (fun j => (Equiv.funSplitAt i (∀ t, D t)).symm (a,z) j t)) =
    ∏ t, x t ((Equiv.funSplitAt i (D t)).symm (a t,fun j => z j t))
  refine prod_congr rfl fun t _ => congrArg (fun w => x t w) ?_
  funext j
  by_cases h : j = i
  · subst j; simp [Equiv.funSplitAt,Equiv.piSplitAt]
  simp [Equiv.funSplitAt,Equiv.piSplitAt,h]

theorem mixed_reduce_form (i : ι) (x : ∀ t, Register (ι → D t)) (y z : ∀ t, Register (D t)) :
    ⟪piTensorKet y,reduceTo i (mixedKet x) (piTensorKet z)⟫_ℂ =
      ∏ t, ⟪y t,reduceTo i (x t) (z t)⟫_ℂ := by
  simp only [reduceTo,sum_apply,inner_sum,rankOne_apply,inner_smul_right,mixed_slice,
    piTensor_inner,Fintype.prod_sum,prod_mul_distrib]
  exact (flipMixed {j : ι // j ≠ i} ν D).sum_comp (fun a =>
    (∏ t, ⟪slice i (x t) (a t),z t⟫_ℂ) * ∏ t, ⟪y t,slice i (x t) (a t)⟫_ℂ)

variable {W : ν → Type} [∀ t, Fintype (W t)] [∀ t, Nonempty (W t)] {n m : ν → ℕ}

theorem mixed_marginal (i : ι) (x : ∀ t, Register (ι → D t))
    (F : ∀ t, Flags (W t) (Register (D t)) (n t) (m t)) (w : ∀ t, W t)
    (h : ∀ t, Fintype.card (Fin (m t)) = Fintype.card (D t))
    (hm : ∀ t, reduceTo i (x t) = spectralSum ((F t).p (w t)) ((F t).u (w t))) :
    reduceTo i (mixedKet x) = spectralSum ((mixedFlags F h).p w) ((mixedFlags F h).u w) := by
  have hs : spectralSum ((mixedFlags F h).p w) ((mixedFlags F h).u w) =
      spectralSum (mixedP F w) (mixedU F w) :=
    (sortAt (mixedP F w)).sum_comp (fun a =>
      (mixedP F w a : ℂ) • rankOne ℂ (mixedU F w a) (mixedU F w a))
  rw [hs]
  let V := piTensorBasis (fun t => (F t).v) h
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun j => ext_inner_left_basis V.toBasis fun k => ?_
  change ⟪V k,reduceTo i (mixedKet x) (V j)⟫_ℂ =
    ⟪V k,spectralSum (mixedP F w) (mixedU F w) (V j)⟫_ℂ
  simp only [V,piTensorBasis_apply,mixed_reduce_form,hm]
  exact (mixed_form (fun t => (F t).p (w t)) (fun t => (F t).u (w t)) _ _).symm

end
end S7
