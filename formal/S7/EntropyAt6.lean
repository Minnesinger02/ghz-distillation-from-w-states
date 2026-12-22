module

public import S7.LogBounds

/-! Interval for the binary entropy at determinant 1/6. All four log
bounds and both square-root comparisons are proved over the reals. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section
set_option maxHeartbeats 6500000

theorem entropy_at_6 :
    7440075512490012/10^16 < f (1/6) ∧ f (1/6) < 7440075512490015/10^16 := by
  have h1 : (-155435868307643587:ℝ)/10^17 ≤ log (1056624327025935588727/5000000000000000000000) ∧
      log (1056624327025935588727/5000000000000000000000) ≤ (-155435868307643584:ℝ)/10^17 := by
    apply shifted_log_bracket (431624327025935588727/1681624327025935588727) _ _ _ 3 16 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h2 : (-23740078615161916:ℝ)/10^17 ≤ log (1-(1056624327025935588727/5000000000000000000000)) ∧
      log (1-(1056624327025935588727/5000000000000000000000)) ≤ (-23740078615161913:ℝ)/10^17 := by
    apply shifted_log_bracket (1443375672974064411273/6443375672974064411273) _ _ _ 1 15 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h3 : (-155435868307643587:ℝ)/10^17 ≤ log (422649730810374235491/2000000000000000000000) ∧
      log (422649730810374235491/2000000000000000000000) ≤ (-155435868307643584:ℝ)/10^17 := by
    apply shifted_log_bracket (172649730810374235491/672649730810374235491) _ _ _ 3 16 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h4 : (-23740078615161916:ℝ)/10^17 ≤ log (1-(422649730810374235491/2000000000000000000000)) ∧
      log (1-(422649730810374235491/2000000000000000000000)) ≤ (-23740078615161913:ℝ)/10^17 := by
    apply shifted_log_bracket (577350269189625764509/2577350269189625764509) _ _ _ 1 15 <;>
      norm_num [oddPolynomial,sum_range_succ]
  exact entropy_bracket h1 h2 h3 h4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end S7
