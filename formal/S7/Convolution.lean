module

public import S7.Coefficients
public import Mathlib.Algebra.BigOperators.Intervals

/-! Recover the convolution in (38) by summing rectangular layers.
These identities account for every possible split of both exponents. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

/-- Remove the first row and last column successively. Each layer has
exactly one cell at each of the indicated sums of its two indices. -/
theorem rectangular_layers (F : ℕ → ℝ) (a b : ℕ) (h : b ≤ a) :
    (∑ s ∈ range (a+1), ∑ t ∈ range (b+1), F (s+t+1)) =
    ∑ j ∈ range (b+1), ∑ m ∈ Ico (j+1) (a+b+2-j), F m := by
  induction b generalizing F a with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, sum_range_one, Nat.sub_zero]
    rw [sum_Ico_eq_sum_range, show a+2-1=a+1 by omega]
    exact sum_congr rfl fun i _ => by rw [add_comm 1]
  | succ b ih =>
    cases a with
    | zero => omega
    | succ a =>
      have h' : b ≤ a := by omega
      have rest := ih (fun n => F (n+1)) a h'
      have rem :
          (∑ s ∈ range (a+1), ∑ t ∈ range (b+1), F (s+1+t+1)) =
          ∑ j ∈ range (b+1), ∑ m ∈ Ico (j+1+1) (a+1+(b+1)+2-(j+1)), F m := by
        apply Eq.trans _ (Eq.trans rest _)
        · exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by
            rw [show s+1+t+1=s+t+1+1 by omega]
        · refine sum_congr rfl fun j hj => ?_
          rw [sum_Ico_add']
          have := mem_range.mp hj
          rw [show a+b+2-j+1=a+1+(b+1)+2-(j+1) by omega]
      have boundary :
          (∑ s ∈ range (a+1), F (s+1+(b+1)+1)) +
              (∑ t ∈ range (b+1+1), F (0+t+1)) =
            ∑ m ∈ Ico (0+1) (a+1+(b+1)+2-0), F m := by
        rw [sum_Ico_eq_sum_range,
            show a+1+(b+1)+2-0-(0+1)=b+1+1+(a+1) by omega,
            sum_range_add (fun k => F (0+1+k)) (b+1+1) (a+1), add_comm]
        congr 1
        · exact sum_congr rfl fun i _ => by rw [show 0+i+1=0+1+i by omega]
        · exact sum_congr rfl fun i _ => by rw [show i+1+(b+1)+1=0+1+(b+1+1+i) by omega]
      rw [sum_range_succ', sum_range_succ' (fun j => ∑ m ∈ Ico (j+1) (a+1+(b+1)+2-j), F m)]
      simp only [sum_range_succ (fun t => F (_ + 1 + t + 1)) (b+1), sum_add_distrib]
      rw [rem, add_assoc, boundary]

/-- The coefficient of u^α v^β in the product of the two divided
differences for h and F. -/
def dividedConvolution (α β : ℕ) : ℝ :=
  ∑ s ∈ range (α+1), ∑ t ∈ range (β+1), c (s+t+1) * b (α-s+(β-t)+1)

theorem convolution_identity (α β : ℕ) (h : β ≤ α) :
    dividedConvolution α β = rightCoefficient α β := by
  let F := fun m : ℕ => c m * b (α+β+2-m)
  unfold dividedConvolution rightCoefficient
  apply Eq.trans _ (Eq.trans (rectangular_layers F α β h) _)
  · refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    have := mem_range.mp hs
    have := mem_range.mp ht
    unfold F
    rw [show α-s+(β-t)+1=α+β+2-(s+t+1) by omega]
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    dsimp only [F]
    rw [show α+β+1-j+1=α+β+2-j by omega, show α+β+1-j+j+1=α+β+2 by omega]

theorem convolution_le_left (α β : ℕ) (h : β ≤ α) :
    dividedConvolution α β ≤ leftCoefficient α β := by
  rw [convolution_identity α β h]
  exact coefficient_comparison _ _ h

end
end S7
