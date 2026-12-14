module

public import S7.Instrument
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The joint-spectrum argument for coherent decoding in (9), and the
weighted passage from full bins to the error term in (7). -/
@[expose] public section
namespace S7
open Finset
noncomputable section

/-- On a joint eigenvector the receiver effects are numbers in [0,1]. -/
theorem spectrum_product {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    1 - ∏ i ∈ s, Real.sqrt (t i) ≤ ∑ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ht a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1 :=
      fun i hi => ht i (mem_insert_of_mem hi)
    have ub : (∏ i ∈ s, Real.sqrt (t i)) ≤ 1 := by
      apply prod_le_one₀ (fun i _ => Real.sqrt_nonneg _)
      exact fun i hi => Real.sqrt_le_one.mpr (hs i hi).2
    have ra : t a ≤ Real.sqrt (t a) := by
      nlinarith [Real.sq_sqrt h.1, Real.sqrt_nonneg (t a), h.1, h.2]
    have ra' : Real.sqrt (t a) ≤ 1 := Real.sqrt_le_one.mpr h.2
    rw [prod_insert ha, sum_insert ha]
    linarith [ih hs, mul_nonneg (sub_nonneg.mpr ra') (sub_nonneg.mpr ub)]

def spectralOverlap {ι α : Type*} (s : Finset ι) (U : Finset α)
    (p : α → ℝ) (t : α → ι → ℝ) :=
  ∑ x ∈ U, p x * ∏ i ∈ s, Real.sqrt (t x i)

def errorSum {ι α : Type*} (s : Finset ι) (U : Finset α)
    (p : α → ℝ) (t : α → ι → ℝ) :=
  ∑ i ∈ s, ∑ x ∈ U, p x * (1 - t x i)

/-- U may include the uniformly weighted word position as well as a
joint eigenvector. The conclusion uses the sum of the marginal errors. -/
theorem spectral_overlap_lower {ι α : Type*} (s : Finset ι) (U : Finset α)
    (p : α → ℝ) (t : α → ι → ℝ) (hp : ∀ x ∈ U, 0 ≤ p x)
    (hn : ∑ x ∈ U, p x = 1) (ht : ∀ x ∈ U, ∀ i ∈ s, 0 ≤ t x i ∧ t x i ≤ 1) :
    1 - spectralOverlap s U p t ≤ errorSum s U p t := by
  unfold spectralOverlap errorSum
  rw [sum_comm (s:=s) (t:=U)]
  calc
    _ = ∑ x ∈ U, p x * (1 - ∏ i ∈ s, Real.sqrt (t x i)) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hn]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (spectrum_product _ _ (ht x hx)) (hp x hx)

theorem spectral_distance_bound {ι α : Type*} (s : Finset ι) (U : Finset α)
    (p : α → ℝ) (t : α → ι → ℝ) (hp : ∀ x ∈ U, 0 ≤ p x)
    (hn : ∑ x ∈ U, p x = 1) (ht : ∀ x ∈ U, ∀ i ∈ s, 0 ≤ t x i ∧ t x i ≤ 1) :
    Real.sqrt (1 - spectralOverlap s U p t ^ 2) ≤ Real.sqrt (2 * errorSum s U p t) := by
  apply Real.sqrt_le_sqrt
  nlinarith [spectral_overlap_lower s U p t hp hn ht, sq_nonneg (1 - spectralOverlap s U p t)]

/-- Subnormalized full-bin probabilities allow an arbitrary failure tail. -/
theorem full_bin_bound {β : Type*} (B : Finset β) (p d e : β → ℝ) (tail E : ℝ)
    (hp : ∀ b ∈ B, 0 ≤ p b) (hm : ∑ b ∈ B, p b ≤ 1)
    (he : ∀ b ∈ B, d b ^ 2 ≤ 2 * e b) (hE : ∑ b ∈ B, p b * e b ≤ E) :
    tail + ∑ b ∈ B, p b * d b ≤ tail + Real.sqrt (2*E) := by
  let a := ∑ b ∈ B, p b * d b
  have h : 0 ≤ ∑ b ∈ B, (p b * d b ^ 2 - 2*a*(p b*d b) + a^2*p b) := by
    apply sum_nonneg
    intro b hb
    convert mul_nonneg (hp b hb) (sq_nonneg (d b - a)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  have h₂ : ∑ b ∈ B, p b * d b ^ 2 ≤ 2*E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 2 by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    nlinarith [mul_le_mul_of_nonneg_left (he b hb) (hp b hb)]
  apply add_le_add_right
  change a ≤ _
  have sq : a^2 ≤ 2*E := by
    change 0 ≤ _ - 2*a*a + a^2 * (∑ b ∈ B, p b) at h
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg a)]
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*E by nlinarith [sq_nonneg a]), Real.sqrt_nonneg (2*E)]

/-- All full bins together. The spectrum can depend on the bin.
The hypotheses are a normalized spectral decomposition in each bin,
a pure-state distance comparison and the mean-error budget from packing. -/
theorem joint_recovery_bound {ι α β : Type*}
    (s : Finset ι) (U : Finset α) (B : Finset β)
    (p : β → α → ℝ) (t : β → α → ι → ℝ)
    (w d : β → ℝ) (tail E : ℝ)
    (hp : ∀ b ∈ B, ∀ x ∈ U, 0 ≤ p b x)
    (hn : ∀ b ∈ B, ∑ x ∈ U, p b x = 1)
    (ht : ∀ b ∈ B, ∀ x ∈ U, ∀ i ∈ s, 0 ≤ t b x i ∧ t b x i ≤ 1)
    (hw : ∀ b ∈ B, 0 ≤ w b) (hm : ∑ b ∈ B, w b ≤ 1)
    (hd : ∀ b ∈ B, d b ^ 2 ≤ 1 - spectralOverlap s U (p b) (t b) ^ 2)
    (he : ∑ b ∈ B, w b * errorSum s U (p b) (t b) ≤ E) :
    tail + ∑ b ∈ B, w b * d b ≤ tail + Real.sqrt (2*E) := by
  refine full_bin_bound B w d (fun b => errorSum s U (p b) (t b)) tail E hw hm ?_ he
  intro b hb
  apply le_trans (hd b hb)
  nlinarith [spectral_overlap_lower s U (p b) (t b) (hp b hb) (hn b hb) (ht b hb),
    sq_nonneg (1 - spectralOverlap s U (p b) (t b))]

end
end S7
