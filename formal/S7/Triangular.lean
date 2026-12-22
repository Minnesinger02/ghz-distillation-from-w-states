module

public import S7.Columns
public import S7.LocalControls

/-! Pure instruments in an outcome-dependent orthonormal output
frame. The two diagonal entries are nonnegative, fixed before the
other parties' records are known. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

structure QR (X : Type) [Fintype X] extends Tri X where
  diag₀ : ∀ x, A x = ↑‖A x‖
  diag₁ : ∀ x, C x = ↑‖C x‖

variable {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem qr_columns (u v : X → E) (h0 : ∑ x, ‖u x‖^2 = 1)
    (h1 : ∑ x, ‖v x‖^2 = 1) (ho : ∑ x, ⟪v x,u x⟫_ℂ = 0) :
    ∃ K : QR X, ∀ x, Complex.normSq (K.A x) = ‖u x‖^2 ∧
      Complex.normSq (K.B x) + Complex.normSq (K.C x) = ‖v x‖^2 ∧
      K.A x * conj (K.B x) = ⟪v x,u x⟫_ℂ := by
  obtain ⟨T,h⟩ := pure_columns u v h0 h1 ho
  let A x := (‖T.A x‖:ℂ)
  let B x := (phasor (T.A x))⁻¹ * T.B x
  let C x := (‖T.C x‖:ℂ)
  have ha x : Complex.normSq (A x) = ‖u x‖^2 := by
    rw [← (h x).1]
    simp [A,Complex.normSq_eq_norm_sq]
  have hb x : Complex.normSq (B x) + Complex.normSq (C x) = ‖v x‖^2 := by
    rw [← (h x).2.1]
    simp [B,C,Complex.normSq_eq_norm_sq,phasor_unit]
  have hc x : A x * conj (B x) = ⟪v x,u x⟫_ℂ := by
    rw [← (h x).2.2.1,show A x = _ from (phasor_apply (T.A x)).symm]
    have hp : ‖(phasor (T.A x))⁻¹‖ = 1 := by rw [norm_inv,phasor_unit,inv_one]
    have he := Complex.mul_conj' ((phasor (T.A x))⁻¹)
    rw [hp,Complex.ofReal_one,one_pow] at he
    unfold B
    rw [map_mul]
    linear_combination (T.A x * conj (T.B x))*he
  refine ⟨⟨⟨A,B,C,(sum_congr rfl fun x _ => ha x).trans h0,
    (sum_congr rfl fun x _ => hb x).trans h1,(sum_congr rfl fun x _ => hc x).trans ho⟩,
    ?_,?_⟩,fun x => ⟨ha x,hb x,hc x⟩⟩
  · intro x; simp [A]
  intro x; simp [C]

def triangular (K : Tri X) (b : X) : Qubit →L[ℂ] Qubit :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun k =>
      if k = 0 then K.A b * x 0 + K.B b * x 1 else K.C b * x 1
    map_add' x y := by ext k; fin_cases k <;> simp <;> ring
    map_smul' u x := by ext k; fin_cases k <;> simp <;> ring }

theorem tri_inner (K : Tri X) (x y : Qubit) :
    ∑ b, ⟪triangular K b x,triangular K b y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have h1 : (∑ b, (K.A b*conj (K.A b))) = 1 := by
    simp only [Complex.mul_conj,← Complex.ofReal_sum,K.col0,Complex.ofReal_one]
  have h2 : (∑ b, (K.B b*conj (K.B b) + K.C b*conj (K.C b))) = 1 := by
    simp only [Complex.mul_conj,← Complex.ofReal_add,← Complex.ofReal_sum,K.col1,Complex.ofReal_one]
  have h3 : (∑ b, K.B b*conj (K.A b)) = 0 := by
    simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,mul_comm] using
      congrArg (starRingEnd ℂ) K.orth
  have he b : ⟪triangular K b x,triangular K b y⟫_ℂ =
      (K.A b*conj (K.A b))*(y 0*conj (x 0)) +
      (K.B b*conj (K.B b) + K.C b*conj (K.C b))*(y 1*conj (x 1)) +
      (K.A b*conj (K.B b))*(y 0*conj (x 1)) +
      (K.B b*conj (K.A b))*(y 1*conj (x 0)) := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [triangular,RCLike.inner_apply]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,← sum_mul,
    h1,h2,K.orth,h3,PiLp.inner_apply,Fin.sum_univ_two]
  simp [RCLike.inner_apply]

def triChannel (K : Tri X) : Channel X Qubit Qubit where
  K := triangular K
  complete := by
    apply complete_of_norms
    intro x
    have ht := tri_inner K x x
    simp only [inner_self_eq_norm_sq_to_K] at ht
    exact_mod_cast ht

end
end S7
