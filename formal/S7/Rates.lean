module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-! A comparison of the three real rate formulas without decimal rounding.
Binary entropy in Mathlib is in nats; all three rates below are in bits. -/
@[expose] public section
namespace S7
open Real Set
noncomputable section

def bits (p : ℝ) := binEntropy p / log 2
def rate (r : ℝ) := r / (2 * (r - 1)) * bits (1 / r)
def svw := bits (1/3) - bits ((3 - √5)/6) / 2
def tripartiteUpper := log 3 / (2 * log 2)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem entropy_one_third :
    binEntropy (1/3) = log 3 - (2/3) * log 2 := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  dsimp only
  rw [show 1-(1:ℝ)/3 = 2/3 by norm_num,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one]
  ring

theorem entropy_one_eighth :
    binEntropy (1/8) = 3 * log 2 - (7/8) * log 7 := by
  have h : log 8 = 3 * log 2 := by
    have e := log_pow (2:ℝ) 3
    norm_num at e
    exact e
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  dsimp only
  rw [show 1-(1:ℝ)/8 = 7/8 by norm_num,
      log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one, h]
  ring

theorem half_bit_lt_eighth : log 2 / 2 < binEntropy (1/8) := by
  have h := Real.log_lt_log (show (0:ℝ) < 7^7 by norm_num)
    (show (7:ℝ)^7 < 2^20 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [entropy_one_eighth]
  linarith

theorem svw_entropy_lt :
    binEntropy (1/3) / 2 < binEntropy ((3 - √5)/6) := by
  have hs : √(5:ℝ) < 9/4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have lo : (1:ℝ)/8 < (3-√5)/6 := by linarith
  have hi : (3-√(5:ℝ))/6 ≤ 2⁻¹ := by
    linarith [Real.sqrt_nonneg (5:ℝ)]
  have h := Real.binEntropy_strictMonoOn (show (1:ℝ)/8 ∈ Icc 0 2⁻¹ by
      constructor <;> norm_num)
    (show (3-√(5:ℝ))/6 ∈ Icc 0 2⁻¹ from ⟨by linarith, hi⟩) lo
  linarith [half_bit_lt_eighth, Real.binEntropy_le_log_two (p := (1:ℝ)/3)]

theorem strict_improvement : svw < rate 3 := by
  unfold svw rate bits
  have h := log_two_pos
  field_simp
  linarith [svw_entropy_lt]

theorem open_interval : rate 3 < tripartiteUpper := by
  unfold rate bits tripartiteUpper
  have h := log_two_pos
  have e := Real.log_lt_log (show (0:ℝ) < 3 by norm_num)
    (show (3:ℝ) < 2^2 by norm_num)
  rw [log_pow] at e
  norm_num only [Nat.cast_ofNat] at e
  rw [entropy_one_third]
  field_simp
  linarith

theorem rate_comparison : svw < rate 3 ∧ rate 3 < tripartiteUpper :=
  ⟨strict_improvement, open_interval⟩

end
end S7
