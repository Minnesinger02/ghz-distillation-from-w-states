module

public import S7.FlagBounds
public import S7.GridLoss
public import S7.Uniform
public import S7.GroupCode
public import S7.Orders

/-! Theorem 6. Sum the per-sweep rounding and coding charges on the
actual quadratic mesh. Each charge and the input units are explicit. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def sweepCharge (n r : ℝ) (T k : ℕ) :=
  r^2*log r/T + r^2*(log r*√(n*log n/(r^3*T)) +
    (1+log r+2*log ((T:ℝ)/((k:ℝ)+1)))*log n)

theorem total_charge {n r : ℝ} {T : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r) (ht : 0 < T) :
    ∑ k ∈ range T, sweepCharge n r T k ≤
      log r*(r^2+√(r*n*T*log n)+7*r^2*T*log n) := by
  have hp : 0 < r := by linarith
  have hT : 0 < (T:ℝ) := by positivity
  have hn' : 0 < n := by linarith
  have hl := log_pos (show 1 < n by linarith)
  have hr' : 1/2 ≤ log r := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ r by linarith)]
  have he : (T:ℝ)*r^2*√(n*log n/(r^3*T)) = √(r*n*T*log n) := by
    rw [← sqrt_sq (show 0 ≤ (T:ℝ)*r^2 by positivity),← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have hh : (T:ℝ)*(1+log r)+2*(∑ k ∈ range T, log ((T:ℝ)/((k:ℝ)+1))) ≤ 7*T*log r := by
    linarith only [sweep_log_sum ht,mul_le_mul_of_nonneg_left hr' hT.le]
  unfold sweepCharge
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hT.ne']
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ r^2*log n by positivity)]

def idealSweep (b T k : ℕ) := balanced b (quadLevel (b+1) T (↑(k+1:ℕ))) (quadLevel (b+1) T k)

theorem finite_losses {n C : ℝ} {b T : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b) (ht : 0 < T)
    (hc : 1 ≤ C) (m : ℕ → ℕ)
    (h : ∀ k ∈ range T, n*idealSweep b T k - (m k:ℝ)*log 2 ≤ C*sweepCharge n (b+1) T k) :
    n*rate ((b:ℝ)+1) - (∑ k ∈ range T, (m k:ℝ)) ≤
      128*C*log (b+1)*fourLosses n (b+1) T := by
  let r := (b:ℝ)+1
  have hr : 3 ≤ r := by
    unfold r
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hl : 1/2 ≤ log r := by
    have hl := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at hl
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ r by linarith)]
  have hl2 : 1/2 ≤ log 2 := by
    have h' := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h'; linarith
  have hC : 0 < C := by linarith
  have hn' : 0 < n := by linarith
  have hp : 0 < r := by linarith
  have hn0 := log_pos (show 1 < n by linarith)
  have hl' : 0 < log r := by linarith
  have he : equalValue b (1/r) = rate r := by
    have hh : r-1 = (b:ℝ) := by unfold r; ring
    rw [equalValue,rate,← hh,f_symmetric (by linarith)]
    rw [sub_add_cancel]
  obtain ⟨hx,hy,hg⟩ := grid_loss_upper hb ht
  change quadLevel r T T = 1/r at hy
  rw [grid_identity _ hx,hy,he] at hg
  change rate r*log 2-(∑ k ∈ range T, idealSweep b T k) ≤ 32/(r*T^2) at hg
  have hs := sum_le_sum h
  rw [sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum] at hs
  have hq := hs.trans (mul_le_mul_of_nonneg_left (total_charge hn hr ht) hC.le)
  have ha := mul_le_mul_of_nonneg_left hg hn'.le
  let A := n/(r*T^2)
  let D := r^2+√(r*n*T*log n)+7*r^2*T*log n
  have hA : 32*A ≤ 64*C*log r*A := by
    have hh : 32 ≤ 64*C*log r := by nlinarith
    exact mul_le_mul_of_nonneg_right hh (by unfold A; positivity)
  have hD : D ≤ 64*(fourLosses n r T - A) := by
    unfold D A fourLosses
    linarith only [sq_nonneg r,sqrt_nonneg (r*n*T*log n),
      show 0 ≤ r^2*T*log n by positivity]
  have hv : 0 ≤ fourLosses n r T := by unfold fourLosses; positivity
  have hi := mul_le_mul_of_nonneg_left hD (show 0 ≤ C*log r by positivity)
  apply le_of_mul_le_mul_right _ log_two_pos
  change (n*rate r-_)*log 2 ≤ 128*C*log r*fourLosses n r T*log 2
  unfold A at hA hi
  change n * (∑ k ∈ range T, idealSweep b T k) - _ ≤ C*(log r*D) at hq
  rw [show n*(32/(r*T^2)) = 32*(n/(r*T^2)) by ring] at ha
  linarith only [hq,ha,hA,hi,mul_le_mul_of_nonneg_left hl2
    (show 0 ≤ 128*C*log r*fourLosses n r T by positivity)]

theorem uniform_from_sweeps {n C : ℝ} {b : ℕ} (hn : 2 ≤ n) (hb : 2 ≤ b)
    (hc : 1 ≤ C) (m : ℕ → ℕ)
    (h : let r := (b:ℝ)+1
         let T := sweepCount n r
         32 ≤ n/(r^3*log n) → ∀ k ∈ range T,
           n*idealSweep b T k - (m k:ℝ)*log 2 ≤ C*sweepCharge n r T k) :
    let r := (b:ℝ)+1
    let T := sweepCount n r
    n*rate r*(1-2048*C*(r^3*log n/n)^((2:ℝ)/5)) ≤ (∑ k ∈ range T, (m k:ℝ)) ∧
      (32 ≤ n/(r^3*log n) → 2 ≤ T ∧ r^2*T ≤ n) := by
  intro r T
  have hr : 3 ≤ r := by
    unfold r
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [show 2048*C = 16*(128*C) by ring]
  refine uniform_deficit hn hr (sum_nonneg fun _ _ => by positivity)
    (by linarith) (fun hQ => finite_losses hn hb ?_ hc m (h hQ))
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by linarith) (by norm_num)

end
end S7
