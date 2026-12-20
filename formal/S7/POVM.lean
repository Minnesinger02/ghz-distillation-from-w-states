module

public import S7.Decoder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

/-! Existence of a complete decoding POVM, including singular sums of
tests. The kernel contribution is assigned to one existing output. -/
@[expose] public section
namespace S7
open Finset CFC
noncomputable section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {κ : Type*} [Fintype κ] [Nonempty κ]

theorem complete_povm (Q : κ → A) (hq : ∀ k, 0 ≤ Q k)
    (hf : (spectrum ℝ (sqrt (∑ k, Q k))).Finite) :
    ∃ E : κ → A, (∀ k, 0 ≤ E k) ∧ (∑ k, E k) = 1 ∧
      ∀ k, sqrt (∑ j, Q j) * E k * sqrt (∑ j, Q j) = Q k := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let H := ∑ k, Q k
  let R := sqrt H
  have hr : IsSelfAdjoint R := .of_nonneg (sqrt_nonneg _)
  have h0 : 0 ≤ H := sum_nonneg fun k _ => hq k
  have hs : R*R = H := sqrt_mul_sqrt_self H h0
  obtain ⟨V,hv,hc,hi⟩ := support_inverse R hr hf
  let P := R*V
  have hp : IsSelfAdjoint P := by
    change star (R*V) = R*V
    rw [star_mul,hr.star_eq,hv.star_eq,hc]
  have hpR : P*R = R := hi
  have hRp : R*P = R := by unfold P; rw [hc,← mul_assoc,hi]
  have hpp : P*P=P := by change P*(R*V) = _; rw [← mul_assoc,hpR]
  have hker : 0 ≤ 1-P := by
    have h := star_mul_self_nonneg (1-P)
    rw [((IsSelfAdjoint.one A).sub hp).star_eq,sub_mul,one_mul,mul_sub,mul_one,
      hpp,sub_self,sub_zero] at h
    exact h
  let E := fun k => V*Q k*V + if k = k₀ then 1-P else 0
  refine ⟨E,fun k => add_nonneg (hv.conjugate_nonneg (hq k)) (by split <;> order),?_,?_⟩
  · have he : V * H * V = P := by rw [← hs,← mul_assoc,← hc,hi]
    unfold E
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',ite_eq_left (mem_univ _),he,
      add_sub_cancel]
  intro k
  have hle : Q k ≤ R*R := hs.symm ▸ single_le_sum (f:=Q) (fun j _ => hq j) (mem_univ k)
  have ht : R*(V*Q k*V)*R = Q k := by
    rw [← mul_assoc,← mul_assoc,mul_assoc _ V R,← hc]
    exact compress_test hp hRp (hq k) hle
  change R*E k*R=Q k
  unfold E
  rw [mul_add,add_mul,ht]
  split <;> simp [mul_sub,hRp]

theorem pgm_bound (Q : κ → A) (hq : ∀ k, 0 ≤ Q k) (hu : ∀ k, Q k ≤ 1)
    (hf : (spectrum ℝ (sqrt (∑ k, Q k))).Finite) :
    ∃ E : κ → A, (∀ k, 0 ≤ E k) ∧ (∑ k, E k) = 1 ∧
      ∀ k, 1-E k ≤ 2*(1-Q k)+4*((∑ j, Q j)-Q k) := by
  obtain ⟨E,hE,hs,hN⟩ := complete_povm Q hq hf
  refine ⟨E,hE,hs,fun k => hayashi_nagaoka (hq k) (hu k)
    (single_le_sum (fun j _ => hq j) (mem_univ k)) (hE k) ?_ (hN k)⟩
  exact (single_le_sum (f:=E) (fun j _ => hE j) (mem_univ k)).trans_eq hs

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem matrix_decoder {δ : Type*} [Fintype δ] [DecidableEq δ]
    (Q : κ → Matrix δ δ ℂ) (hq : ∀ k, 0 ≤ Q k) (hu : ∀ k, Q k ≤ 1) :
    ∃ E : κ → Matrix δ δ ℂ, (∀ k, 0 ≤ E k) ∧ (∑ k, E k) = 1 ∧
      ∀ k, 1-E k ≤ 2*(1-Q k)+4*((∑ j, Q j)-Q k) :=
  pgm_bound Q hq hu Matrix.finite_real_spectrum

end
end S7
