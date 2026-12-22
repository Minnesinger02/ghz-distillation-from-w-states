module

public import S7.TableEntropy
public import S7.NumericalRates
public import S7.BalancedCredit

/-! Rounding to six places in the examples and Table I. Bounds are strict, including the computational basis benchmark close to a rounding boundary. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3900000

/-- The displayed number is k millionths. No tie convention is needed. -/
def Rounded6 (k : ℕ) (x : ℝ) :=
  2*(k:ℝ)-1 < 2000000*x ∧ 2000000*x < 2*(k:ℝ)+1

theorem three_sweep_formula (x y : ℝ) :
    balanced 2 x y =
      (f (2*x^2)-f (2*y^2)+(f (y*(x+y))-f (x*(x+y)))/2)*log 2 := by
  norm_num [balanced,entropyDiff,phi,sum_range_succ]
  ring_nf

def fourSweepBits :=
  (balanced 2 (1/3) (1/4) + balanced 2 (1/4) (1/6) +
    balanced 2 (1/6) (1/12) + balanced 2 (1/12) 0)/log 2

theorem four_sweep_bracket :
    68410525253604/10^14 < fourSweepBits ∧ fourSweepBits < 68410525253605/10^14 := by
  have h : fourSweepBits = f (2/9) +
      (f (7/48) - f (7/36) + f (5/72) - f (5/48) +
        f (1/48) - f (1/24) - f (1/144))/2 := by
    unfold fourSweepBits
    rw [div_eq_iff log_two_pos.ne']
    norm_num [three_sweep_formula]
    ring
  rw [h]
  constructor <;> linarith [entropy_third_bracket,entropy_point_7_48,
    entropy_point_7_36,entropy_point_5_72,entropy_point_5_48,entropy_point_1_48,
    entropy_point_1_24,entropy_point_1_144]

theorem table_values :
    Rounded6 584963 (log (3/2)/log 2) ∧
    Rounded6 643272 (balanced 2 (1/3) 0/log 2) ∧
    Rounded6 673788 ((balanced 2 (1/3) (1/6)+balanced 2 (1/6) 0)/log 2) ∧
    Rounded6 684105 fourSweepBits ∧
    Rounded6 688722 (rate 3) ∧
    Rounded6 792481 tripartiteUpper := by
  rw [one_sweep_value,two_sweep_value,mul_div_cancel_right₀ _ log_two_pos.ne',
    mul_div_cancel_right₀ _ log_two_pos.ne']
  constructor
  · rw [Rounded6,log_div (by norm_num) (by norm_num)]
    have hp := log_two_pos
    constructor <;> push_cast <;> field_simp <;> linarith [log_two_bracket,log_three_bracket]
  norm_num only [Rounded6,Nat.cast_ofNat]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [svw_bracket,two_sweep_bracket,four_sweep_bracket,three_rate_bracket,ceiling_bracket]

def positionBits (k : ℕ) (x y : ℝ) := receiverSum 2 k x y / (2*log 2)

theorem two_sweep_positions :
    Rounded6 174288 (positionBits 0 (1/3) (1/6)) ∧
    Rounded6 150859 (positionBits 1 (1/3) (1/6)) ∧
    Rounded6 118662 (positionBits 2 (1/3) (1/6)) ∧
    Rounded6 136329 (positionBits 0 (1/6) 0) ∧
    Rounded6 93649 (positionBits 1 (1/6) 0) ∧
    positionBits 2 (1/6) 0 = 0 := by
  have hp := log_two_pos
  norm_num [Rounded6,positionBits,receiverSum,early,late,others]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    field_simp <;> linarith [entropy_third_bracket,entropy_at_9,entropy_at_6,entropy_at_12,
      entropy_at_36,entropy_point_1_18]

theorem receiver_values :
    Rounded6 918296 (f (2/9)) ∧ Rounded6 744008 (f (1/6)) ∧
    Rounded6 107758 (early 2 1 (1/3) (1/6)/log 2) ∧
    Rounded6 193960 (late 2 1 (1/3) (1/6)/log 2) := by
  unfold early late
  rw [mul_div_cancel_right₀ _ log_two_pos.ne',mul_div_cancel_right₀ _ log_two_pos.ne']
  norm_num [Rounded6,others]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [entropy_third_bracket,entropy_at_9,entropy_at_6,entropy_at_12]

end
end S7
