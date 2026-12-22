module

public import S7.TensorLaw
public import S7.PartySpace

/-! Product spectra for varying flag alphabets and quantum dimensions.
Each position has its own eigenvalue count and its own basis. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D W : ι → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (W i)]
    {n m : ι → ℕ} (F : ∀ i, Flags (W i) (Register (D i)) (n i) (m i))

theorem mixed_form {I : ι → Type} [∀ i, Fintype (I i)]
    (p : ∀ i, I i → ℝ) (u : ∀ i, I i → Register (D i)) (x y : ∀ i, Register (D i)) :
    ⟪piTensorKet x,spectralSum (fun z : ∀ i, I i => ∏ i, p i (z i))
      (fun z => piTensorKet (fun i => u i (z i))) (piTensorKet y)⟫_ℂ =
      ∏ i, ⟪x i, spectralSum (p i) (u i) (y i)⟫_ℂ := by
  simp only [spectral_form,piTensor_inner,Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]

def mixedP (w : ∀ i, W i) (x : ∀ i, Fin (n i)) := ∏ i, (F i).p (w i) (x i)
def mixedU (w : ∀ i, W i) (x : ∀ i, Fin (n i)) := piTensorKet (fun i => (F i).u (w i) (x i))
def mixedQ (k : ∀ i, Fin (m i)) := ∏ i, (F i).q (k i)

theorem mixed_gram (h : ∀ i, Fintype.card (Fin (m i)) = Fintype.card (D i)) :
    MeanGram (mixedP F) (mixedU F) (mixedQ F) (piTensorBasis (fun i => (F i).v) h) := by
  let V := piTensorBasis (fun i => (F i).v) h
  let A := ∑ w, spectralSum (mixedP F w) (mixedU F w)
  let B := (Fintype.card (∀ i, W i):ℂ) • spectralSum (mixedQ F) V
  have he (x y : ∀ i, Register (D i)) : ⟪piTensorKet x,A (piTensorKet y)⟫_ℂ =
      ⟪piTensorKet x,B (piTensorKet y)⟫_ℂ := by
    have hh (i) :
        (∑ w, ⟪x i,spectralSum ((F i).p w) ((F i).u w) (y i)⟫_ℂ) =
        (Fintype.card (W i):ℂ)*⟪x i,spectralSum (F i).q (F i).v (y i)⟫_ℂ := by
      have ho := congrArg (fun T : Register (D i) →L[ℂ] Register (D i) => ⟪x i,T (y i)⟫_ℂ)
        (flags_gram (F i))
      simpa only [sum_apply,inner_sum,smul_apply,inner_smul_right] using ho
    have hv : ⇑V = fun z => piTensorKet (fun i => (F i).v (z i)) :=
      funext (piTensorBasis_apply _ h)
    have hl (w) : ⟪piTensorKet x,spectralSum (mixedP F w) (mixedU F w) (piTensorKet y)⟫_ℂ =
        ∏ i, ⟪x i,spectralSum ((F i).p (w i)) ((F i).u (w i)) (y i)⟫_ℂ :=
      mixed_form (fun i => (F i).p (w i)) (fun i => (F i).u (w i)) x y
    simp only [A,B,sum_apply,inner_sum,hl,smul_apply,inner_smul_right,hv]
    rw [← Fintype.prod_sum (fun i w => ⟪x i,spectralSum ((F i).p w) ((F i).u w) (y i)⟫_ℂ)]
    simp only [hh,prod_mul_distrib,Fintype.card_pi,Nat.cast_prod]
    exact congrArg ((∏ i, (Fintype.card (W i):ℂ)) * ·)
      (mixed_form (fun i => (F i).q) (fun i => (F i).v) x y).symm
  have hab : A.toLinearMap = B.toLinearMap := by
    refine V.toBasis.ext fun j => ext_inner_left_basis V.toBasis fun k => ?_
    change ⟪V k,A (V j)⟫_ℂ = ⟪V k,B (V j)⟫_ℂ
    simp only [V,piTensorBasis_apply]
    exact he _ _
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hab x

def mixedFlags [∀ i, Nonempty (W i)] (h : ∀ i, Fintype.card (Fin (m i)) = Fintype.card (D i)) :=
  ordered (mixedP F) (mixedU F) (mixedQ F) (piTensorBasis (fun i => (F i).v) h)
    (fun w x => prod_nonneg fun i _ => (F i).nn _ _)
    (fun w => by
      unfold mixedP
      rw [← Fintype.prod_sum (fun i => (F i).p (w i))]
      exact prod_eq_one fun i _ => (F i).norm _)
    (fun w x => piTensor_unit _ fun i => (F i).unit _ _) (gram_expansion (mixed_gram F h))

end
end S7
