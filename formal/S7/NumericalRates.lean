module

public import S7.EntropyAt6
public import S7.EntropyAt9
public import S7.EntropyAt12
public import S7.EntropyAt36
public import S7.Sweep

/-! Certified intervals in bits. The integer constants denote exact
rationals. The two sweeps have endpoints 1/3, 1/6, 0. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1450000


def twoSweepBits := f (2/9)+(f (1/12)-f (1/6)-f (1/36))/2

theorem third_root : f (2/9) = bits (1/3) := by
  have hh := f_symmetric (r:=3) (by norm_num)
  norm_num at hh
  exact hh

theorem ninth_root : f (1/9) = bits ((3-√5)/6) := by
  have hh : 1-(4:ℝ)*(1/9) = 5/3^2 := by norm_num
  rw [f,smallRoot,hh,sqrt_div (by norm_num),sqrt_sq (by norm_num)]
  congr 1
  ring

theorem one_sweep_value : balanced 2 (1/3) 0 = svw*log 2 := by
  norm_num [balanced,entropyDiff,phi,sum_range_succ,third_root,ninth_root,svw]
  ring

theorem two_sweep_value :
    balanced 2 (1/3) (1/6)+balanced 2 (1/6) 0 = twoSweepBits*log 2 := by
  norm_num [balanced,entropyDiff,phi,sum_range_succ,twoSweepBits]
  ring

theorem entropy_third_bracket :
    91829583405448951/10^17 < f (2/9) ∧ f (2/9) < 91829583405448953/10^17 := by
  rw [third_root,bits,entropy_one_third,lt_div_iff₀ log_two_pos,div_lt_iff₀ log_two_pos]
  constructor <;> linarith [log_two_bracket,log_three_bracket]

theorem svw_bracket :
    64327195426311/10^14 < svw ∧ svw < 64327195426312/10^14 := by
  rw [svw,← ninth_root,← third_root]
  constructor <;> linarith [entropy_third_bracket,entropy_at_9]

theorem two_sweep_bracket :
    67378772185234/10^14 < twoSweepBits ∧ twoSweepBits < 67378772185235/10^14 := by
  unfold twoSweepBits
  constructor <;> linarith [entropy_third_bracket,entropy_at_12,entropy_at_6,entropy_at_36]

theorem three_rate_bracket :
    68872187554086713/10^17 < rate 3 ∧ rate 3 < 68872187554086714/10^17 := by
  rw [rate,bits,entropy_one_third]
  have h := log_two_pos
  constructor <;> field_simp <;> linarith [log_two_bracket,log_three_bracket]

theorem ceiling_bracket :
    79248125036057/10^14 < tripartiteUpper ∧ tripartiteUpper < 79248125036058/10^14 := by
  unfold tripartiteUpper
  have h := log_two_pos
  constructor <;> field_simp <;> linarith [log_two_bracket,log_three_bracket]

theorem two_sweep_margin : svw < 67/100 ∧ 67/100 < twoSweepBits ∧ twoSweepBits < rate 3 := by
  exact ⟨by linarith [svw_bracket],by linarith [two_sweep_bracket],
    by linarith [two_sweep_bracket,three_rate_bracket]⟩

end
end S7
