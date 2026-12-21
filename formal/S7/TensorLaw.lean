module

public import S7.TensorFlags

/-! Identify the joint spectral atoms after sorting, including their
probability weights. This derives the ProductBasis used in the code. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section

abbrev AtomSpace (W : Type) (n m : ℕ) := W × Fin n × Fin m

variable {W D ι : Type} [Fintype W] [Fintype D] {n m : ℕ}

def atomP (F : Flags W (Register D) n m) (z : AtomSpace W n m) := F.p z.1 z.2.1
def atomQ (F : Flags W (Register D) n m) (z : AtomSpace W n m) := F.q z.2.2
def atomWeight (F : Flags W (Register D) n m) (z : AtomSpace W n m) :=
  jointMass F z.1 z.2.1 z.2.2 / (Fintype.card W:ℝ)
def chiNat (F : Flags W (Register D) n m) := shannon F.q - avg fun w => shannon (F.p w)

theorem atom_total [Nonempty W] (F : Flags W (Register D) n m) :
    ∑ z, atomWeight F z = 1 := by
  have hp : 0 < (Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [atomWeight,Fintype.sum_prod_type,← sum_div,mass_row,F.norm,sum_const,card_univ,
    nsmul_eq_mul,mul_one,div_self hp.ne']

theorem atom_mean (F : Flags W (Register D) n m) :
    ∑ z, atomWeight F z*(log (atomP F z)-log (atomQ F z)) = chiNat F := by
  simpa only [atomWeight,atomP,atomQ,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,
    chiNat,shannon,avg] using information_mean F

variable [Fintype ι] [DecidableEq ι] (F : ι → Flags W (Register D) n m)

def waveIndex : (ι → AtomSpace W n m) ≃
    ((ι → W) × Fin (Fintype.card (ι → Fin n)) × Fin (Fintype.card (ι → Fin m))) where
  toFun x := (fun i => (x i).1,
    (sortAt (tensorP F fun i => (x i).1)).symm (fun i => (x i).2.1),
    Fintype.equivFin _ (fun i => (x i).2.2))
  invFun z := fun i => (z.1 i,sortAt (tensorP F z.1) z.2.1 i,
    (Fintype.equivFin _).symm z.2.2 i)
  left_inv x := by funext i; simp
  right_inv z := by simp

def tensor_law [Nonempty W] (h : Fintype.card (Fin m) = Fintype.card D) :
    ProductBasis (tensorFlags F h) (fun i => atomP (F i)) (fun i => atomQ (F i))
      (fun i => atomWeight (F i)) where
  index := waveIndex F
  given x := by simp [waveIndex,tensorFlags,ordered,tensorP,atomP]
  mean x := by simp [waveIndex,tensorFlags,ordered,tensorQ,atomQ]
  mass x := by
    simp only [waveIndex,Equiv.coe_fn_mk,tensorFlags,ordered,Equiv.apply_symm_apply,
      OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,atomWeight,jointMass,tensorP,
      tensorU,tensor_basis_apply,tensor_inner,norm_prod,prod_div_distrib,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,prod_pow]

theorem tensor_moment [Nonempty W] (h : Fintype.card (Fin m) = Fintype.card D) :
    moment (tensorFlags F h) (∑ i, chiNat (F i)) =
      ∑ i, moment (F i) (chiNat (F i)) := by
  rw [product_moment _ (tensor_law F h) _ (fun i => atom_total (F i)) (fun i => atom_mean (F i))]
  simp only [sumVar,atomWeight,atomP,atomQ,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,
    moment,avg,jointMass,mul_sum,mul_assoc]

end
end S7
