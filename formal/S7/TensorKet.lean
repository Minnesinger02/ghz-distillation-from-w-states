module

public import S7.GramLaw
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Hilbert tensor powers in the joint computational basis. The local
basis and the spectral data can vary with the position. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section

abbrev Register (D : Type) [Fintype D] := EuclideanSpace ℂ D
variable {ι D I J : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype I] [Fintype J]

def tensorKet (x : ι → Register D) : Register (ι → D) :=
  WithLp.toLp 2 (fun z => ∏ i, x i (z i))

theorem tensor_inner (x y : ι → Register D) :
    ⟪tensorKet x,tensorKet y⟫_ℂ = ∏ i, ⟪x i,y i⟫_ℂ := by
  simp only [tensorKet,PiLp.inner_apply,RCLike.inner_apply,map_prod,
    Fintype.prod_sum,prod_mul_distrib]

theorem tensor_unit (x : ι → Register D) (hx : ∀ i, ‖x i‖ = 1) : ‖tensorKet x‖ = 1 := by
  have h : ⟪tensorKet x,tensorKet x⟫_ℂ = 1 := by
    rw [tensor_inner]
    simp [inner_self_eq_norm_sq_to_K,hx]
  have ht := norm_sq_eq_re_inner (𝕜:=ℂ) (tensorKet x)
  rw [h,RCLike.one_re] at ht
  nlinarith [norm_nonneg (tensorKet x)]

variable (v : ι → OrthonormalBasis J ℂ (Register D))

theorem tensor_orthonormal :
    Orthonormal ℂ (fun z : ι → J => tensorKet (fun i => v i (z i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [tensor_inner]
  split
  · next h =>
      subst y
      exact prod_eq_one fun i _ => by rw [orthonormal_iff_ite.mp (v i).orthonormal,ite_eq_left rfl]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) ((v i).orthonormal.inner_eq_zero hi)

def tensorBasis (h : Fintype.card J = Fintype.card D) :
    OrthonormalBasis (ι → J) ℂ (Register (ι → D)) :=
  OrthonormalBasis.mk (tensor_orthonormal v)
    ((tensor_orthonormal v).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace,Fintype.card_fun,Fintype.card_fun,h])).ge

theorem tensor_basis_apply (h : Fintype.card J = Fintype.card D) (z : ι → J) :
    tensorBasis v h z = tensorKet (fun i => v i (z i)) := by
  rw [tensorBasis,OrthonormalBasis.coe_mk]

theorem tensor_form (p : ι → I → ℝ) (u : ι → I → Register D) (x y : ι → Register D) :
    ⟪tensorKet x,spectralSum (fun z : ι → I => ∏ i, p i (z i))
      (fun z => tensorKet (fun i => u i (z i))) (tensorKet y)⟫_ℂ =
      ∏ i, ⟪x i, spectralSum (p i) (u i) (y i)⟫_ℂ := by
  simp only [spectral_form,tensor_inner,Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]

end
end S7
