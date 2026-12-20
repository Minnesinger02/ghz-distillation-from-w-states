module

public import S7.Recovery

/-! Converting a second-moment estimate into a finite code bound.
Weights at a zero eigenvalue require no logarithmic estimate. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype W] {n m r : ℕ}

def moment (F : Flags W E n m) (s : ℝ) := avg fun w =>
  ∑ i, F.p w i * ∑ k, ‖⟪F.v k,F.u w i⟫_ℂ‖^2 *
    (log (F.p w i)-log (F.q k)-s)^2

theorem threshold_square {p q x a s t : ℝ} (hp : 0 < p) (ha : a+t ≤ s) (ht : 0 < t) :
    (if exp (-a)*p < q then x^2 else 0)*t^2 ≤ x^2*(log p-log q-s)^2 := by
  split
  next h =>
    have hh := log_lt_log (mul_pos (exp_pos _) hp) h
    rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hh
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg x)
  rw [zero_mul]
  positivity

theorem spectral_chebyshev (F : Flags W E n m) {s a t : ℝ} (ht : 0 < t)
    (ha : a+t ≤ s) : lowTail F a ≤ moment F s / t^2 := by
  rw [le_div_iff₀ (by positivity),lowTail,moment,avg,avg,div_mul_eq_mul_div,sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (F.nn w i).eq_or_lt with hz|hp
  · simp [← hz]
  rw [mul_assoc,rejected,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => threshold_square hp ha ht) hp.le

theorem packing_slack {L M : ℕ} (hL : 2 ≤ L) {a t : ℝ}
    (hM : (M:ℝ) ≤ exp (a-t)) :
    4*((M:ℝ)-1)*(exp (-a)/(1-(L:ℝ)⁻¹)) ≤ 8*exp (-t) := by
  have h2 : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hh : (1:ℝ)/2 ≤ 1-(L:ℝ)⁻¹ := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2
    rw [one_div (L:ℝ)] at hi
    linarith
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  have he : exp (a-t)*exp (-a) = exp (-t) := by rw [← exp_add]; congr 1; ring
  linarith only [he,mul_le_mul_of_nonneg_right hM (exp_pos (-a)).le,exp_pos (-a),
    mul_le_mul_of_nonneg_left hh (exp_pos (-t)).le]

theorem fee_bound (F : Fin r → Flags W E n m) (a s : Fin r → ℝ)
    {M : ℕ} (hL : 2 ≤ Fintype.card W) {V t : ℝ} (ht : 0 < t)
    (ha : ∀ j, a j+t ≤ s j) (hM : ∀ j, (M:ℝ) ≤ exp (a j-t))
    (hv : ∀ j, moment (F j) (s j) ≤ V) :
    decodeFee F a M ≤ (r:ℝ)*(2*(V/t^2)+8*exp (-t)) := by
  have he : (∑ _j : Fin r, (2*(V/t^2)+8*exp (-t))) =
      (r:ℝ)*(2*(V/t^2)+8*exp (-t)) := by simp [mul_add]
  refine le_trans ?_ he.le
  exact sum_le_sum fun j _ => add_le_add (mul_le_mul_of_nonneg_left
    ((spectral_chebyshev _ ht (ha j)).trans (div_le_div_of_nonneg_right (hv j) (sq_nonneg _)))
    (by norm_num)) (packing_slack hL (hM j))

def finiteError (r N : ℕ) (V d : ℝ) := exp (-2*N*d) +
  √(2*((r:ℝ)*(2*(N*V/(N*d)^2)+8*exp (-(N*d)))))

theorem vanishing_error (r : ℕ) (V : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun N => finiteError r N V d) atTop (𝓝 0) := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h1 := tendsto_exp_neg_atTop_nhds_zero.comp (hc.atTop_mul_const hd)
  have h2 := tendsto_exp_neg_atTop_nhds_zero.comp (hc.atTop_mul_const (by positivity : 0 < 2*d))
  have h3 : Tendsto (fun N : ℕ => (N:ℝ)*V/((N:ℝ)*d)^2) atTop (𝓝 0) := by
    have H := tendsto_const_nhds (x:=V/d^2) |>.div_atTop hc
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    field_simp
  have H := h2.add ((((h3.const_mul 2).add (h1.const_mul 8)).const_mul
    (r:ℝ)).const_mul 2).sqrt
  simpa [finiteError,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using H

end
end S7
