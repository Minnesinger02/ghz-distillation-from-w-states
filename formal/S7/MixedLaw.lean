module

public import S7.MixedStatistic

/-! Identify the one-word spectral tail exactly with a sum of independent
one-position spectral log likelihoods, also for varying dimensions. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D W : ι → Type} [∀ i, Fintype (D i)] [∀ i, Fintype (W i)]
    {n m : ι → ℕ} (F : ∀ i, Flags (W i) (Register (D i)) (n i) (m i))

def mixedIndex : (∀ i, AtomSpace (W i) (n i) (m i)) ≃
    ((∀ i, W i) × Fin (Fintype.card (∀ i, Fin (n i))) × Fin (Fintype.card (∀ i, Fin (m i)))) where
  toFun x := (fun i => (x i).1,
    (sortAt (mixedP F fun i => (x i).1)).symm (fun i => (x i).2.1),
    Fintype.equivFin _ (fun i => (x i).2.2))
  invFun z := fun i => (z.1 i,sortAt (mixedP F z.1) z.2.1 i,
    (Fintype.equivFin _).symm z.2.2 i)
  left_inv x := by funext i; simp
  right_inv z := by simp

def mixed_law [∀ i, Nonempty (W i)] (h : ∀ i, Fintype.card (Fin (m i)) = Fintype.card (D i)) :
    MixedBasis (mixedFlags F h) (fun i => atomP (F i)) (fun i => atomQ (F i))
      (fun i => atomWeight (F i)) where
  index := mixedIndex F
  given x := by simp [mixedIndex,mixedFlags,ordered,mixedP,atomP]
  mean x := by simp [mixedIndex,mixedFlags,ordered,mixedQ,atomQ]
  mass x := by
    simp only [mixedIndex,Equiv.coe_fn_mk,mixedFlags,ordered,Equiv.apply_symm_apply,
      OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,atomWeight,jointMass,mixedP,
      mixedU,piTensorBasis_apply,piTensor_inner,norm_prod,prod_div_distrib,prod_mul_distrib,
      Fintype.card_pi,Nat.cast_prod,prod_pow]

theorem mixed_word_moment [∀ i, Nonempty (W i)] (h : ∀ i, Fintype.card (Fin (m i)) = Fintype.card (D i)) :
    moment (mixedFlags F h) (∑ i, chiNat (F i)) =
      ∑ i, moment (F i) (chiNat (F i)) := by
  rw [mixed_moment _ (mixed_law F h) _ (fun i => atom_total (F i)) (fun i => atom_mean (F i))]
  simp only [mixedVar,atomWeight,atomP,atomQ,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,
    moment,avg,jointMass,mul_sum,mul_assoc]

theorem mixed_word_tail [∀ i, Nonempty (W i)]
    (h : ∀ i, Fintype.card (Fin (m i)) = Fintype.card (D i)) (a : ℝ) :
    lowTail (mixedFlags F h) a = ∑ x : ∀ i, AtomSpace (W i) (n i) (m i),
      if (∑ i, (log (atomP (F i) (x i))-log (atomQ (F i) (x i)))) < a
      then ∏ i, atomWeight (F i) (x i) else 0 := by
  have he := mixed_statistic _ (mixed_law F h) (fun y => if y < a then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at he
  rw [information_tail,he]

end
end S7
