module

public import S7.TensorKet
public import S7.DensityFlags

/-! Construct the full word ensemble from one-position data. No
independence of the later decoding errors is required. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {ι D W : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype W]
    {n m : ℕ} (F : ι → Flags W (Register D) n m)

def tensorP (w : ι → W) (x : ι → Fin n) := ∏ i, (F i).p (w i) (x i)
def tensorU (w : ι → W) (x : ι → Fin n) := tensorKet (fun i => (F i).u (w i) (x i))
def tensorQ (k : ι → Fin m) := ∏ i, (F i).q (k i)

theorem tensor_gram (h : Fintype.card (Fin m) = Fintype.card D) :
    MeanGram (tensorP F) (tensorU F) (tensorQ F) (tensorBasis (fun i => (F i).v) h) := by
  let V := tensorBasis (fun i => (F i).v) h
  let A := ∑ w, spectralSum (tensorP F w) (tensorU F w)
  let B := (Fintype.card (ι → W):ℂ) • spectralSum (tensorQ F) V
  have he (x y : ι → Register D) : ⟪tensorKet x,A (tensorKet y)⟫_ℂ =
      ⟪tensorKet x,B (tensorKet y)⟫_ℂ := by
    have hh (i) :
        (∑ w, ⟪x i,spectralSum ((F i).p w) ((F i).u w) (y i)⟫_ℂ) =
        (Fintype.card W:ℂ)*⟪x i,spectralSum (F i).q (F i).v (y i)⟫_ℂ := by
      have ho := congrArg (fun T : Register D →L[ℂ] Register D => ⟪x i,T (y i)⟫_ℂ)
        (flags_gram (F i))
      simpa only [sum_apply,inner_sum,smul_apply,inner_smul_right] using ho
    have hv : ⇑V = fun z => tensorKet (fun i => (F i).v (z i)) :=
      funext (tensor_basis_apply _ h)
    have hl (w) : ⟪tensorKet x,spectralSum (tensorP F w) (tensorU F w) (tensorKet y)⟫_ℂ =
        ∏ i, ⟪x i,spectralSum ((F i).p (w i)) ((F i).u (w i)) (y i)⟫_ℂ :=
      tensor_form (fun i => (F i).p (w i)) (fun i => (F i).u (w i)) x y
    simp only [A,B,sum_apply,inner_sum,hl,smul_apply,inner_smul_right,hv]
    rw [← Fintype.prod_sum (fun i w => ⟪x i,spectralSum ((F i).p w) ((F i).u w) (y i)⟫_ℂ)]
    simp only [hh,prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
    exact congrArg ((Fintype.card W:ℂ)^Fintype.card ι * ·)
      (tensor_form (fun i => (F i).q) (fun i => (F i).v) x y).symm
  have hab : A.toLinearMap = B.toLinearMap := by
    refine V.toBasis.ext fun j => ext_inner_left_basis V.toBasis fun k => ?_
    change ⟪V k,A (V j)⟫_ℂ = ⟪V k,B (V j)⟫_ℂ
    simp only [V,tensor_basis_apply]
    exact he _ _
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hab x

def tensorFlags [Nonempty W] (h : Fintype.card (Fin m) = Fintype.card D) :=
  ordered (tensorP F) (tensorU F) (tensorQ F) (tensorBasis (fun i => (F i).v) h)
    (fun w x => prod_nonneg fun i _ => (F i).nn _ _)
    (fun w => by
      unfold tensorP
      rw [← Fintype.prod_sum (fun i => (F i).p (w i))]
      exact prod_eq_one fun i _ => (F i).norm _)
    (fun w x => tensor_unit _ fun i => (F i).unit _ _) (gram_expansion (tensor_gram F h))

end
end S7
