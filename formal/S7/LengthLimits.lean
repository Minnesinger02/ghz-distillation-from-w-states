module

public import S7.Supply

/-! Consequences of the uniform estimate. The fixed-r statement gives
explicit constants for both big-O terms for every n ≥ 2. For varying r,
the nonnegative fractional shortfall tends to zero. -/
@[expose] public section
namespace S7
open Real Filter Topology Finset
noncomputable section

def FullOutput (b n k m : ℕ) (ε : ℝ) :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U),
    Fitted U (blockState (copies n (initial (b+1)))) b k m ε

theorem uniform_extract {b n : ℕ} {c C : ℝ} (h : UniformOutput b n c C) :
    let r := (b:ℝ)+1
    ∃ k m : ℕ, k ≤ (b+1)^2 * sweepCount n r ∧
      n*rate r*(1-C*(r^3*log n/n)^((2:ℝ)/5)) ≤ (m:ℝ) ∧ FullOutput b n k m ((n:ℝ)^(-c)) := by
  obtain ⟨α,_,_,σ,w,_,_,_,_,_,k,m,hk,hm,he⟩ := h
  exact ⟨k,m,hk,hm,Positions n w,_,_,he⟩

theorem rate_strict_pos {r : ℝ} (hr : 3 ≤ r) : 0 < rate r := by
  have hp : 0 < r := by linarith
  exact lt_of_lt_of_le (div_pos (log_pos (by linarith)) (mul_pos (by positivity) log_two_pos))
    (rate_floor hr)

theorem fixed_length_algebra {n r C : ℝ} (hn : 1 < n) (hr : 3 ≤ r) :
    n * rate r * (C*(r^3*log n/n)^((2:ℝ)/5)) =
    (rate r*C*(r^3)^((2:ℝ)/5))*n^((3:ℝ)/5)*(log n)^((2:ℝ)/5) := by
  have hp : 0 < n := by linarith
  have hr' : 0 < r := by linarith
  have hl := log_pos hn
  rw [div_rpow (by positivity) hp.le,mul_rpow (by positivity) hl.le]
  have hx : n^((3:ℝ)/5) = n/n^((2:ℝ)/5) := by
    rw [show (3:ℝ)/5 = 1-2/5 by norm_num,rpow_sub hp,rpow_one]
  rw [hx]
  ring

theorem fixed_broadcast_algebra {n r : ℝ} (hn : 1 < n) (hr : 3 ≤ r) :
    (sweepCount n r : ℝ) ≤ (n/log n)^((1:ℝ)/5) := by
  have hp : 0 < n := by linarith
  have hl := log_pos hn
  have hr' : 1 ≤ r := by linarith
  unfold sweepCount
  refine (Nat.floor_le (by positivity)).trans (rpow_le_rpow (by positivity) ?_ (by norm_num))
  exact div_le_div_of_nonneg_left hp.le hl (le_mul_of_one_le_left hl.le (one_le_pow₀ hr'))

theorem fixed_length_output {b : ℕ} (hb : 2 ≤ b) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ k m : ℕ, FullOutput b n k m ((n:ℝ)^(-c)) ∧
      (k:ℝ) ≤ ((b:ℝ)+1)^2*((n:ℝ)/log n)^((1:ℝ)/5) ∧
      (n:ℝ)*rate ((b:ℝ)+1) - m ≤ A*(n:ℝ)^((3:ℝ)/5)*(log n)^((2:ℝ)/5) := by
  obtain ⟨C,hC,h⟩ := uniform_output hc
  let r := (b:ℝ)+1
  have hr : 3 ≤ r := by unfold r; exact_mod_cast (show 3 ≤ b+1 by omega)
  have hv := rate_strict_pos hr
  have hp : 0 < r := by linarith
  refine ⟨rate r*C*(r^3)^((2:ℝ)/5),by positivity,fun n hn => ?_⟩
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨k,m,hk,hm,he⟩ := uniform_extract (h b n hb hn)
  refine ⟨k,m,he,?_,?_⟩
  · have hk' : (k:ℝ) ≤ r^2 * (sweepCount n r:ℝ) := by
      unfold r
      exact_mod_cast hk
    exact hk'.trans (mul_le_mul_of_nonneg_left (fixed_broadcast_algebra hn' hr) (sq_nonneg _))
  rw [← fixed_length_algebra hn' hr]
  unfold r
  linarith only [hm]

def deficitFraction (n b m : ℕ) :=
  max 0 (1-(m:ℝ)/((n:ℝ)*rate ((b:ℝ)+1)))

theorem growing_length_output {c : ℝ} (hc : 0 < c) (b : ℕ → ℕ) (hb : ∀ᶠ n in atTop, 2 ≤ b n)
    (hg : Tendsto (fun n => ((b n:ℝ)+1)^3 * log n / n) atTop (𝓝 0)) :
    ∃ k m : ℕ → ℕ, (∀ᶠ n in atTop, FullOutput (b n) n (k n) (m n) ((n:ℝ)^(-c))) ∧
      Tendsto (fun n => deficitFraction n (b n) (m n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(-c)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := uniform_output hc
  have hw (n : ℕ) : ∃ k m : ℕ, (2 ≤ n ∧ 2 ≤ b n) →
      FullOutput (b n) n k m ((n:ℝ)^(-c)) ∧
      deficitFraction n (b n) m ≤ C*(((b n:ℝ)+1)^3*log n/n)^((2:ℝ)/5) := by
    by_cases hn : 2 ≤ n ∧ 2 ≤ b n
    · obtain ⟨k,m,_,hm,he⟩ := uniform_extract (h (b n) n hn.2 hn.1)
      have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hp : 0 < (n:ℝ) := by linarith
      have hl := log_pos hn'
      have hr : 3 ≤ (b n:ℝ)+1 := by exact_mod_cast (show 3 ≤ b n+1 by omega)
      refine ⟨k,m,fun _ => ⟨he,max_le (by positivity) ?_⟩⟩
      rw [sub_le_comm,le_div_iff₀ (mul_pos hp (rate_strict_pos hr)),mul_comm]
      exact hm
    exact ⟨0,0,fun e => (hn e).elim⟩
  choose k m hh using hw
  have ev := ((eventually_ge_atTop 2).and hb).mono (fun n hn => hh n hn)
  refine ⟨k,m,ev.mono (fun n hn => hn.1),?_,
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop⟩
  have hlim := (hg.rpow_const (p:=(2:ℝ)/5) (Or.inr (by norm_num))).const_mul C
  rw [zero_rpow (by norm_num : (2:ℝ)/5 ≠ 0),mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => le_max_left _ _) (ev.mono fun n hn => hn.2)

end
end S7
