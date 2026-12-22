module

public import S7.LogBounds

/-! Interval for the binary entropy at determinant 1/36. All four log
bounds and both square-root comparisons are proved over the reals. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section
set_option maxHeartbeats 6500000

theorem entropy_at_36 :
    1872985985687723/10^16 < f (1/36) ∧ f (1/36) < 1872985985687726/10^16 := by
  have h1 : (-355450664326714107:ℝ)/10^17 ≤ log (285954792089683170661/10000000000000000000000) ∧
      log (285954792089683170661/10000000000000000000000) ≤ (-355450664326714104:ℝ)/10^17 := by
    apply shifted_log_bracket (129704792089683170661/442204792089683170661) _ _ _ 6 18 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h2 : (-2901229518896897:ℝ)/10^17 ≤ log (1-(285954792089683170661/10000000000000000000000)) ∧
      log (1-(285954792089683170661/10000000000000000000000)) ≤ (-2901229518896894:ℝ)/10^17 := by
    apply shifted_log_bracket (4714045207910316829339/14714045207910316829339) _ _ _ 1 20 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h3 : (-355450664326714107:ℝ)/10^17 ≤ log (142977396044841585331/5000000000000000000000) ∧
      log (142977396044841585331/5000000000000000000000) ≤ (-355450664326714104:ℝ)/10^17 := by
    apply shifted_log_bracket (64852396044841585331/221102396044841585331) _ _ _ 6 18 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h4 : (-2901229518896897:ℝ)/10^17 ≤ log (1-(142977396044841585331/5000000000000000000000)) ∧
      log (1-(142977396044841585331/5000000000000000000000)) ≤ (-2901229518896894:ℝ)/10^17 := by
    apply shifted_log_bracket (2357022603955158414669/7357022603955158414669) _ _ _ 1 20 <;>
      norm_num [oddPolynomial,sum_range_succ]
  exact entropy_bracket h1 h2 h3 h4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end S7
