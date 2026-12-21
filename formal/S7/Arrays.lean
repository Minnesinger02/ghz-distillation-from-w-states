module

public import S7.Subsystem
public import S7.ProductCode

/-! Tensoring independent inputs and regrouping the data by party.
An array is indexed by party first, then position. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {ι D ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype D]

def collectKet (x : ν → Register (ι → D)) : Register (ι → ν → D) :=
  WithLp.toLp 2 (fun z => ∏ t, x t (fun i => z i t))

def transposeWords (ι ν D : Type) : (ι → ν → D) ≃ (ν → ι → D) where
  toFun z t i := z i t
  invFun z i t := z t i
  left_inv _ := rfl
  right_inv _ := rfl

theorem collect_unit (x : ν → Register (ι → D)) (hx : ∀ t, ‖x t‖ = 1) :
    ‖collectKet x‖ = 1 := by
  have h := tensor_unit x hx
  have he : ‖collectKet x‖^2 = ‖tensorKet x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact (transposeWords ι ν D).sum_comp (fun z => ‖tensorKet x z‖^2)
  rw [h,one_pow] at he
  nlinarith [norm_nonneg (collectKet x)]

theorem collected_slice (i : ι) (x : ν → Register (ι → D)) (z : Rest i (ν → D)) :
    slice i (collectKet x) z = tensorKet (fun t => slice i (x t) (fun j => z j t)) := by
  ext a
  change (∏ t, x t (fun j => (Equiv.funSplitAt i (ν → D)).symm (a,z) j t)) =
    ∏ t, x t ((Equiv.funSplitAt i D).symm (a t,fun j => z j t))
  refine prod_congr rfl fun t _ => congrArg (fun w => x t w) ?_
  funext j
  by_cases h : j = i
  · subst j; simp [Equiv.funSplitAt,Equiv.piSplitAt]
  simp [Equiv.funSplitAt,Equiv.piSplitAt,h]

theorem collected_form (i : ι) (x : ν → Register (ι → D)) (y z : ν → Register D) :
    ⟪tensorKet y,reduceTo i (collectKet x) (tensorKet z)⟫_ℂ =
      ∏ t, ⟪y t,reduceTo i (x t) (z t)⟫_ℂ := by
  simp only [reduceTo,sum_apply,inner_sum,rankOne_apply,inner_smul_right,collected_slice,
    tensor_inner,Fintype.prod_sum,prod_mul_distrib]
  exact (transposeWords {j : ι // j ≠ i} ν D).sum_comp (fun a =>
    (∏ t, ⟪slice i (x t) (a t),z t⟫_ℂ) * ∏ t, ⟪y t,slice i (x t) (a t)⟫_ℂ)

variable {W : Type} [Fintype W] [Nonempty W] {n m : ℕ}

theorem spectral_tr (p : Fin n → ℝ) (u : Fin n → Register D)
    (A : Register D →L[ℂ] Register D) :
    trState (spectralSum p u) A = ensemble p u A := by
  unfold spectralSum
  simp only [trState,toLinearMap_sum,mul_sum,map_sum,Complex.re_sum]
  change _ = ∑ i, p i*vectorState (u i) A
  refine sum_congr rfl fun i _ => ?_
  have hs : ((p i:ℂ) • rankOne ℂ (u i) (u i)).toLinearMap =
      (p i:ℂ) • (rankOne ℂ (u i) (u i)).toLinearMap := rfl
  rw [hs,mul_smul_comm,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  exact congrArg (p i * ·) (congrFun (trace_pure (u i)) A)

theorem collect_marginal (i : ι) (x : ν → Register (ι → D))
    (F : ν → Flags W (Register D) n m) (w : ν → W)
    (h : Fintype.card (Fin m) = Fintype.card D)
    (hm : ∀ t, reduceTo i (x t) = spectralSum ((F t).p (w t)) ((F t).u (w t))) :
    reduceTo i (collectKet x) = spectralSum ((tensorFlags F h).p w) ((tensorFlags F h).u w) := by
  have hs : spectralSum ((tensorFlags F h).p w) ((tensorFlags F h).u w) =
      spectralSum (tensorP F w) (tensorU F w) :=
    (sortAt (tensorP F w)).sum_comp (fun a =>
      (tensorP F w a : ℂ) • rankOne ℂ (tensorU F w a) (tensorU F w a))
  rw [hs]
  let V := tensorBasis (fun t => (F t).v) h
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun j => ext_inner_left_basis V.toBasis fun k => ?_
  change ⟪V k,reduceTo i (collectKet x) (V j)⟫_ℂ =
    ⟪V k,spectralSum (tensorP F w) (tensorU F w) (V j)⟫_ℂ
  simp only [V,tensor_basis_apply,collected_form,hm]
  exact (tensor_form (fun t => (F t).p (w t)) (fun t => (F t).u (w t)) _ _).symm

end
end S7
