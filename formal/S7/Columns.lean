module

public import S7.Receiver
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! Lemma 8. Reduce arbitrary Hilbert-space columns to the triangular
form, preserving their full complex Gram matrix on each outcome. -/
@[expose] public section
namespace S7
open Finset Real
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype κ]

theorem triangular_columns (u v : E) :
    ∃ A B C : ℂ, Complex.normSq A = ‖u‖^2 ∧
      Complex.normSq B + Complex.normSq C = ‖v‖^2 ∧
      A * conj B = ⟪v,u⟫_ℂ ∧ (u = 0 → A = 0 ∧ B = 0) := by
  by_cases h : u = 0
  · exact ⟨0,0,‖v‖,by simp [h],by simp [Complex.normSq_eq_norm_sq],by simp [h],by simp⟩
  have hp := norm_pos_iff.mpr h
  let B := conj ⟪v,u⟫_ℂ / (‖u‖:ℂ)
  have hb : ‖B‖ ≤ ‖v‖ := by
    simp only [B,norm_div,RCLike.norm_conj,Complex.norm_real,norm_norm]
    exact (div_le_iff₀ hp).mpr (norm_inner_le_norm _ _)
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  refine ⟨‖u‖,B,√(‖v‖^2-‖B‖^2),by simp [Complex.normSq_eq_norm_sq],?_,?_,by simp [h]⟩
  · simp only [Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt hd]
    ring
  simp [B,mul_div_cancel₀,h]

theorem pure_columns (u v : κ → E) (h0 : ∑ z, ‖u z‖^2 = 1)
    (h1 : ∑ z, ‖v z‖^2 = 1) (ho : ∑ z, ⟪v z,u z⟫_ℂ = 0) :
    ∃ K : Tri κ, ∀ z, Complex.normSq (K.A z) = ‖u z‖^2 ∧
      Complex.normSq (K.B z) + Complex.normSq (K.C z) = ‖v z‖^2 ∧
      K.A z * conj (K.B z) = ⟪v z,u z⟫_ℂ ∧ (u z = 0 → K.A z = 0 ∧ K.B z = 0) := by
  choose A B C he using fun z => triangular_columns (u z) (v z)
  refine ⟨⟨A,B,C,?_,?_,?_⟩,he⟩
  · exact (sum_congr rfl fun z _ => (he z).1).trans h0
  · exact (sum_congr rfl fun z _ => (he z).2.1).trans h1
  exact (sum_congr rfl fun z _ => (he z).2.2.1).trans ho

end
end S7
