module

public import S7.LogBounds

/-! Interval for the binary entropy at determinant 1/9. All four log
bounds and both square-root comparisons are proved over the reals. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section
set_option maxHeartbeats 6500000

theorem entropy_at_9 :
    5500477595827573/10^16 < f (1/9) ∧ f (1/9) < 5500477595827576/10^16 := by
  have h1 : (-206103593878731660:ℝ)/10^17 ≤ log (1243378942871436041/9765625000000000000) ∧
      log (1243378942871436041/9765625000000000000) ≤ (-206103593878731657:ℝ)/10^17 := by
    apply shifted_log_bracket (22675817871436041/2464082067871436041) _ _ _ 3 5 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h2 : (-13618863854890281:ℝ)/10^17 ≤ log (1-(1243378942871436041/9765625000000000000)) ∧
      log (1-(1243378942871436041/9765625000000000000)) ≤ (-13618863854890278:ℝ)/10^17 := by
    apply shifted_log_bracket (3639433557128563959/13405058557128563959) _ _ _ 1 17 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h3 : (-206103593878731660:ℝ)/10^17 ≤ log (254644007500070101197/2000000000000000000000) ∧
      log (254644007500070101197/2000000000000000000000) ≤ (-206103593878731657:ℝ)/10^17 := by
    apply shifted_log_bracket (4644007500070101197/504644007500070101197) _ _ _ 3 5 <;>
      norm_num [oddPolynomial,sum_range_succ]
  have h4 : (-13618863854890281:ℝ)/10^17 ≤ log (1-(254644007500070101197/2000000000000000000000)) ∧
      log (1-(254644007500070101197/2000000000000000000000)) ≤ (-13618863854890278:ℝ)/10^17 := by
    apply shifted_log_bracket (745355992499929898803/2745355992499929898803) _ _ _ 1 17 <;>
      norm_num [oddPolynomial,sum_range_succ]
  exact entropy_bracket h1 h2 h3 h4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end S7
