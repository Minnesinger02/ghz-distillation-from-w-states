module

public import S7.LetterLimits

/-! Tensors of local flag isometries on independent pure inputs. The row
maps are exactly the components of that isometry in the flag basis. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {r : ℕ} {R : Receivers i r} (A : ν → Letter R)

structure Preparation (B : Letter R) where
  input : Register (ι → B.D)
  rows : Channel B.W (Register B.D) (Register B.D)
  applied : ∀ w, atSite i (rows.K w) input =
    (↑(√(Fintype.card B.W : ℝ)) : ℂ)⁻¹ • B.x w

variable (P : ∀ t, Preparation (A t))

def pureSource : Residual A := mixedKet (fun t => (P t).input)

def flagRows : Channel (Alphabet A) (Register (Cell A)) (Register (Cell A)) :=
  piTensorChannel (fun t => (P t).rows)

def prepareFlags : Residual A →ₗᵢ[ℂ] BlocksOf (Alphabet A) (Residual A) where
  toFun x := WithLp.toLp 2 fun w => atSite i ((flagRows A P).K w) x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 fun w => atSite i ((flagRows A P).K w) x :
      BlocksOf (Alphabet A) (Residual A))‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
    simp only
    rw [site_slices_norm i x]
    simp_rw [fun w => site_slices_norm i (atSite i ((flagRows A P).K w) x),slice_at]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => channel_norm _ _

theorem block_row (w : Alphabet A) :
    atSite i ((flagRows A P).K w) (pureSource A P) =
      mixedKet (fun t => atSite i ((P t).rows.K (w t)) (P t).input) := by
  suffices ∀ z, slice i (atSite i ((flagRows A P).K w) (pureSource A P)) z =
      slice i (mixedKet (fun t => atSite i ((P t).rows.K (w t)) (P t).input)) z by
    ext s
    let e := Equiv.funSplitAt i (Cell A)
    have hh := congrArg (fun v : Register (Cell A) => v (e s).1) (this (e s).2)
    simpa only [slice,e,Prod.mk.eta,Equiv.symm_apply_apply] using hh
  intro z
  simp only [slice_at,pureSource,mixed_slice]
  exact piOp_ket (fun t => (P t).rows.K (w t)) _

theorem prepare_applied :
    prepareFlags A P (pureSource A P) = flagged (letterWord A) := by
  ext w z
  change atSite i ((flagRows A P).K w) (pureSource A P) z =
    (↑(√(Fintype.card (Alphabet A) : ℝ)) : ℂ)⁻¹ * letterWord A w z
  rw [block_row]
  simp only [Preparation.applied,mixedKet,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul,
    prod_mul_distrib,letterWord,alphabet_card,symbols,Nat.cast_prod,
    sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),Complex.ofReal_prod,prod_inv_distrib]

theorem pure_source_unit : ‖pureSource A P‖ = 1 := by
  rw [← (prepareFlags A P).norm_map,prepare_applied]
  exact flagged_unit _ (fun w => mixed_unit _ fun t => (A t).unit (w t))

theorem residual_unit : ‖letterTarget A‖ = 1 := by
  obtain ⟨w⟩ : Nonempty (Alphabet A) := inferInstance
  rw [← word_correct A w,LinearIsometryEquiv.norm_map]
  exact mixed_unit _ fun t => (A t).unit (w t)

end
end S7
