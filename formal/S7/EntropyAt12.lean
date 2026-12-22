module

public import S7.LogBounds

/-! Interval for the binary entropy at determinant 1/12. All four log
bounds and both square-root comparisons are proved over the reals. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section
set_option maxHeartbeats 6500000

theorem entropy_at_12 :
    4422899254134912/10^16 < f (1/12) ∧ f (1/12) < 4422899254134915/10^16 := by
  have h1 : (-238866915967458901:ℝ)/10^17 ≤ log (917517095361369836337/10000000000000000000000) ∧
      log (917517095361369836337/10000000000000000000000) ≤ (-238866915967458898:ℝ)/10^17 := by
    apply shifted_log_bracket (292517095361369836337/1542517095361369836337) _ _ _ 4 13 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h2 : (-9623749011341133:ℝ)/10^17 ≤ log (1-(917517095361369836337/10000000000000000000000)) ∧
      log (1-(917517095361369836337/10000000000000000000000)) ≤ (-9623749011341130:ℝ)/10^17 := by
    apply shifted_log_bracket (4082482904638630163663/14082482904638630163663) _ _ _ 1 18 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h3 : (-238866915967458901:ℝ)/10^17 ≤ log (458758547680684918169/5000000000000000000000) ∧
      log (458758547680684918169/5000000000000000000000) ≤ (-238866915967458898:ℝ)/10^17 := by
    apply shifted_log_bracket (146258547680684918169/771258547680684918169) _ _ _ 4 13 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h4 : (-9623749011341133:ℝ)/10^17 ≤ log (1-(458758547680684918169/5000000000000000000000)) ∧
      log (1-(458758547680684918169/5000000000000000000000)) ≤ (-9623749011341130:ℝ)/10^17 := by
    apply shifted_log_bracket (2041241452319315081831/7041241452319315081831) _ _ _ 1 18 <;>
      norm_num [oddPolynomial,sum_range_succ]
  exact entropy_bracket h1 h2 h3 h4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end S7
