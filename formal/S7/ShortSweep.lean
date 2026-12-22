module

public import S7.NumericalRates
public import S7.RoleSegment
public import S7.Achievability

/-! One round of three successive physical roles applied to all six orders.
Each role uses one message from each of three possible senders. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000


def triad (a b c : ℝ) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem triad_valid {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : a + b + c ≤ 1) : Valid univ (triad a b c) := by
  constructor
  · intro i _
    unfold triad
    split
    · exact ha
    split <;> assumption
  norm_num [Fin.sum_univ_succ,triad] at *
  linarith

theorem triad_fee (x y : ℝ) :
    pay 0 (triad x x x) (triad y x x) + pay 1 (triad y x x) (triad y y x) +
      pay 2 (triad y y x) (triad y y y) = 2 * balanced 2 x y := by
  simp only [pay,partyS,sum_erase_eq_sub (mem_univ _)]
  norm_num [Fin.sum_univ_succ,triad,balanced,entropyDiff,phi,sum_range_succ]
  ring_nf

theorem short_sweep {x y : ℝ} (hy : 0 ≤ y) (h : y < x) (hx : x ≤ 1/3) :
    RateAt (permute (triad x x x)) (permute (triad y y y)) 2 9 (6*balanced 2 x y) := by
  have hx' := hy.trans h.le
  have h₀ : WeakMove 0 (triad x x x) (triad y x x) := by
    refine ⟨triad_valid hx' hx' hx' (by linarith),hy.trans_lt h,hy,h.le,?_⟩
    intro j hj; simp [triad,hj]
  have h₁ : WeakMove 1 (triad y x x) (triad y y x) := by
    refine ⟨triad_valid hy hx' hx' (by linarith),hy.trans_lt h,hy,h.le,?_⟩
    intro j hj; simp [triad,hj]
  have h₂ : WeakMove 2 (triad y y x) (triad y y y) := by
    refine ⟨triad_valid hy hy hx' (by linarith),hy.trans_lt h,hy,h.le,?_⟩
    intro j hj
    fin_cases j <;> norm_num [triad] at *
  have hh := link_at (link_at (counted_roles (b:=2) (by decide) h₀)
    (counted_roles (b:=2) (by decide) h₁)) (counted_roles (b:=2) (by decide) h₂)
  rw [← add_div,← add_div,← mul_add,← mul_add,triad_fee,Fintype.card_perm,Fintype.card_fin] at hh
  norm_num [Nat.factorial] at hh
  convert hh using 1
  ring

theorem short_rate :
    RateAt (permute (initial 3)) (permute fun _ : Fin 3 => 0) 2 18
      (6*twoSweepBits*log 2) := by
  have h := link_at (short_sweep (x:=1/3) (y:=1/6) (by norm_num) (by norm_num) le_rfl)
    (short_sweep (x:=1/6) (y:=0) le_rfl (by norm_num) (by norm_num))
  rw [← mul_add,two_sweep_value,← mul_assoc] at h
  rw [show triad (1/3) (1/3) (1/3) = initial 3 by funext j; simp [triad,initial],
    show triad 0 0 0 = fun _ => 0 by funext j; simp [triad]] at h
  exact h

end
end S7
