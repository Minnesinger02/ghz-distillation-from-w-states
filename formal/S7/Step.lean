module

public import S7.Entropy
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Intervals

/-! A grid step is an explicit minimum of the receiver losses for every
sender, determined by the number of previously lowered coordinates. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

theorem secant_credit {A B D E c : ℝ} (h0 : 0 ≤ A) (h1 : A < B)
    (h2 : B ≤ D) (h3 : D < E) (h4 : E ≤ 1/4)
    (h5 : c * (E-D) ≤ B-A) :
    c * (f E - f D) ≤ f B - f A := by
  have ha : A ∈ Set.Icc (0:ℝ) (1/4) := ⟨h0, by linarith⟩
  have hb : B ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith, by linarith⟩
  have hd : D ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith, by linarith⟩
  have he : E ∈ Set.Icc (0:ℝ) (1/4) := ⟨by linarith, h4⟩
  have sl : (f E - f D)/(E-D) ≤ (f B - f A)/(B-A) := by
    rcases h2.eq_or_lt with eq|lt
    · subst D
      exact f_concave.slope_anti_adjacent ha he h1 h3
    · exact le_trans (f_concave.slope_anti_adjacent hb he lt h3)
        (f_concave.slope_anti_adjacent ha hd h1 lt)
  have H := (le_div_iff₀ (sub_pos.mpr h1)).mp sl
  have nn := div_nonneg (sub_nonneg.mpr (f_mono hd he h3.le)) (sub_pos.mpr h3).le
  refine le_trans ?_ H
  calc
    _ = (f E - f D)/(E-D) * (c*(E-D)) := by
      have h := sub_pos.mpr h3
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 nn

/-- The sender is k, the receiver j. Positions are zero based. The sum
of the receiver's other weights goes from z to z-d. -/
def loss (b k j : ℕ) (x d : ℝ) : ℝ :=
  let w := if j < k then x-d else x
  let u : ℝ := if j < k then k else ((k:ℝ)+1)
  let z := (b:ℝ)*x - (u-1)*d
  f (w*z) - f (w*(z-d))

/-- A common lower bound for the receiver losses under the determinant
bounds of a single sweep. -/
theorem one_step {b k j : ℕ} {x d E c : ℝ}
    (hb : 2 ≤ b) (hk : k ≤ b) (hj : j ≤ b) (hne : j ≠ k)
    (hd : 0 < d) (hx : d < x)
    (he : (b:ℝ)*x^2 < E) (he' : E ≤ 1/4)
    (hcost : c*(E-(b:ℝ)*x^2) ≤ (x-d)*d) :
    c*(f E - f ((b:ℝ)*x^2)) ≤ loss b k j x d := by
  let w := if j < k then x-d else x
  let u : ℝ := if j < k then k else ((k:ℝ)+1)
  let z := (b:ℝ)*x - (u-1)*d
  have hw : x-d ≤ w ∧ w ≤ x := by unfold w; split <;> constructor <;> linarith
  have hu : 1 ≤ u ∧ u ≤ (b:ℝ) := by
    unfold u
    split <;> constructor <;> exact_mod_cast (by omega)
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hpos : 0 < w := by linarith [hw.1]
  have hz : 0 ≤ z-d := by
    unfold z
    nlinarith [hu.2, mul_nonneg (show 0 ≤ (b:ℝ) by positivity) (sub_nonneg.mpr hx.le)]
  have hz' : z ≤ (b:ℝ)*x := by unfold z; nlinarith [hu.1]
  apply secant_credit (A:=w*(z-d)) (B:=w*z) (D:=(b:ℝ)*x^2)
      (mul_nonneg hpos.le hz) (by nlinarith) _ he he'
  · nlinarith [hw.1]
  · calc
      w*z ≤ x*z := mul_le_mul_of_nonneg_right hw.2 (by linarith)
      _ ≤ x*((b:ℝ)*x) := mul_le_mul_of_nonneg_left hz' (by linarith)
      _ = _ := by ring

def receivers (b k : ℕ) := (range (b+1)).erase k

theorem receivers_nonempty {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (receivers b k).Nonempty := by
  by_cases h : k = 0
  · exact ⟨1, by simp [receivers,h]; omega⟩
  · exact ⟨0, by simp [receivers, Ne.symm h]⟩

def sweepCredit {b : ℕ} (hb : 2 ≤ b) (x d : ℝ) :=
  ∑ k ∈ range (b+1), (receivers b k).inf' (receivers_nonempty hb k)
     (fun j => loss b k j x d)

theorem sweep_credit_lower {b : ℕ} (hb : 2 ≤ b) {x d E c : ℝ}
    (hd : 0 < d) (hx : d < x)
    (he : (b:ℝ)*x^2 < E) (he' : E ≤ 1/4)
    (hcost : c*(E-(b:ℝ)*x^2) ≤ (x-d)*d) :
    ((b:ℝ)+1)*c*(f E - f ((b:ℝ)*x^2)) ≤ sweepCredit hb x d := by
  calc
    _ = ∑ _k ∈ range (b+1), c*(f E - f ((b:ℝ)*x^2)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ _ := by
      refine sum_le_sum fun k hk => le_inf' _ _ ?_
      intro j hj
      have kl := mem_range.mp hk
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have jl := mem_range.mp hj'
      exact one_step hb (by omega) (by omega) hne hd hx he he' hcost

end
end S7
