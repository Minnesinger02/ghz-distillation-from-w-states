module

public import S7.Coefficients
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Accounting in the recursion of Section 6. Entropic quantities enter
as reals. The hypotheses isolate the complement constraints, the
information inequalities and the one-factor potential losses. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

/-- Sum the constraints missing exactly the receiver. H is joint outcome
entropy, h is the local outcome entropy, s and t are the conditional output
entropies given the local and all outcomes, respectively. -/
theorem complement_bound {ι : Type*} [DecidableEq ι] (P : Finset ι) (H : ℝ)
    (R h s t : ι → ℝ)
    (feasible : ∀ j ∈ P, H-h j+t j-s j ≤ ∑ i ∈ P.erase j, R i) :
    ((P.card:ℝ)-1)*(H-∑ i ∈ P, R i) ≤ (∑ j ∈ P, h j)-H + ∑ j ∈ P, (s j-t j) := by
  have hsum : (∑ j ∈ P, (H-h j+t j-s j)) ≤
      ∑ j ∈ P, ((∑ i ∈ P, R i) - R j) := by
    refine sum_le_sum fun j hj => ?_
    rw [← sum_erase_eq_sub hj]
    exact feasible j hj
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum ⊢
  linarith

/-- All losses except a party's own measurement telescope. T k is its
conditional entropy after k operations. The sender index starts at zero. -/
theorem receiver_telescope (T : ℕ → ℝ) {i r : ℕ} (hi : i < r) :
    (∑ k ∈ (range r).erase i, (T k - T (k+1))) = T 0-T r-(T i-T (i+1)) := by
  rw [sum_erase_eq_sub (mem_range.mpr hi), sum_range_sub']

/-- The data-processing slack is the difference of the two accounting
expressions in (31). Here c is I(Y_i:X_i) and c+s-u is I(Y_i:X_i B_i). -/
theorem receiver_dpi {ι : Type*} (P : Finset ι) (A B Y U c s : ι → ℝ)
    (dpi : ∀ i ∈ P, c i + s i - U i ≤ A i - Y i) :
    (∑ i ∈ P, c i) + (∑ i ∈ P, (s i - B i)) ≤
    (∑ i ∈ P, (A i-B i)) - (∑ i ∈ P, (Y i-U i)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun i hi => by linarith [dpi i hi]

/-- A single joint program bounded by separate potential drops. The
only additive quantity required is the sum of the right sides of (30). -/
theorem joint_program_bound {ι κ : Type*} [DecidableEq ι] (P : Finset ι)
    (L : Finset κ) (hr : 2 ≤ P.card) (H : ℝ) (R h s t : ι → ℝ) (C V V' : κ → ℝ)
    (feasible : ∀ j ∈ P, H-h j+t j-s j ≤ ∑ i ∈ P.erase j, R i)
    (additive : (∑ j ∈ P, h j)-H + (∑ j ∈ P, (s j-t j)) = ∑ k ∈ L, C k)
    (localDrop : ∀ k ∈ L, C k ≤ ((P.card:ℝ)-1)*(V k-V' k)) :
    H-(∑ i ∈ P, R i) + (∑ k ∈ L, V' k) ≤ ∑ k ∈ L, V k := by
  have pos : 0 < (P.card:ℝ)-1 := by
    have : (2:ℝ) ≤ P.card := by exact_mod_cast hr
    linarith
  have h₀ := complement_bound P H R h s t feasible
  rw [additive] at h₀
  have h₁ := sum_le_sum localDrop
  rw [← mul_sum, sum_sub_distrib] at h₁
  linarith [le_of_mul_le_mul_left (h₀.trans h₁) pos]

/-- Expected stage inequalities telescope for an arbitrary finite
number of stages. Phi includes all still unused factors per original input. -/
theorem total_credit_bound (g Phi : ℕ → ℝ) (N : ℕ) (hend : 0 ≤ Phi N)
    (h : ∀ k ∈ range N, g k + Phi (k+1) ≤ Phi k) :
    ∑ k ∈ range N, g k ≤ Phi 0 := by
  have h₀ : (∑ k ∈ range N, g k) ≤ ∑ k ∈ range N, (Phi k - Phi (k+1)) :=
    sum_le_sum fun k hk => le_sub_iff_add_le.mpr (h k hk)
  rw [sum_range_sub'] at h₀
  linarith

/-- The two one-sender Bell examples have a strict gain upon pooling. -/
theorem complementary_gain :
    min (1:ℝ) 0 + min (0:ℝ) 1 < min (1+0 : ℝ) (0+1) := by norm_num

end
end S7
