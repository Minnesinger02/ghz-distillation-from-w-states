module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-! The coefficient comparison in the convexity proof. These are infinite
families of inequalities, proved for arbitrary indices, not enumerated. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

def b (n : ℕ) : ℝ := 4 * ((n:ℝ) + 1) / ((2*n+3) * (2*n+5))
def c (n : ℕ) : ℝ := 4 * ((n:ℝ) + 1) / ((2*n+1) * (2*n+3))

set_option maxHeartbeats 1600000 in
/-- Direct polynomial proof, including the exceptional zero index.
In the paper's notation m=j+a+1 and i=m+d. -/
theorem inner_coefficient (j a d : ℕ) :
    c (j+a+1) * b (j+d+1) ≤ 2 * b (j+a+1+d) * b j := by
  unfold b c
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- A whole inner rectangle of the convolution is bounded by the
corresponding contribution on the antisymmetric side. -/
theorem row_coefficient (i j : ℕ) (hj : j ≤ i) :
    (∑ m ∈ Ico (j+1) (i+1), c m * b (i+j+1-m)) ≤
      2 * ((i:ℝ) - j) * b i * b j := by
  calc
    _ ≤ ∑ _m ∈ Ico (j+1) (i+1), 2 * b i * b j := by
      refine sum_le_sum ?_
      intro m hm
      obtain ⟨hl, hu⟩ := mem_Ico.mp hm
      have h := inner_coefficient j (m-j-1) (i-m)
      rw [show j+(m-j-1)+1=m by omega,
          show j+(i-m)+1=i+j+1-m by omega,
          show m+(i-m)=i by omega] at h
      exact h
    _ = _ := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_add_right, Nat.cast_sub hj]
      ring

def leftCoefficient (α β : ℕ) : ℝ :=
  ∑ j ∈ range (β+1), let i := α+β+1-j; 2 * ((i:ℝ)-j) * b i * b j

def rightCoefficient (α β : ℕ) : ℝ :=
  ∑ j ∈ range (β+1), let i := α+β+1-j; ∑ m ∈ Ico (j+1) (i+1), c m * b (i+j+1-m)

theorem coefficient_comparison (α β : ℕ) (h : β ≤ α) :
    rightCoefficient α β ≤ leftCoefficient α β := by
  unfold rightCoefficient leftCoefficient
  refine sum_le_sum fun j hj => row_coefficient _ _ ?_
  have := mem_range.mp hj
  omega

end
end S7
