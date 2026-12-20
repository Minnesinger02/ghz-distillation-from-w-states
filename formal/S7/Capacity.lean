module

public import S7.Converse
public import S7.Optimal

/-! Finite error and rate consequences of the product-Kraus inequality.
Only eventual fidelity ≥ 1/2 is needed for the asymptotic result. -/
@[expose] public section
namespace S7
open Real Filter
noncomputable section

def cap (r : ℕ) : ℝ := log r / (((r:ℝ)-1)*log 2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem output_bits {Z : Type} [Fintype Z] {n d : ℕ} (hr : 3 ≤ Fintype.card ι)
    (A : Z → Rows ι n d) (hd : 0 < d) (ht : basisTNI A) (hp : prob A = 1)
    {u : ℝ} (hu : 0 < u) (hf : u ≤ fidelity A) :
    log d / log 2 ≤ n * cap (Fintype.card ι) - log u / log 2 := by
  have hh := product_overlap hr hd A ht (hp ▸ zero_lt_one)
  rw [hp,one_mul,le_div_iff₀ (by positivity)] at hh
  have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hf _)
    (by positivity)).trans hh
  have hl := Real.log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card ι),Nat.cast_one] at hl
  have h3 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hr1 : 0 < (Fintype.card ι:ℝ)-1 := by linarith
  have h2 := log_two_pos
  unfold cap
  field_simp
  linarith

/-- A sequence may have a different finite record alphabet at every n.
No positivity or uniform lower bound on the individual records is used. -/
theorem rate_ceiling (hr : 3 ≤ Fintype.card ι) (R : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ (z : ℕ) (A : Fin z → Rows ι n (2^⌊(n:ℝ)*R⌋₊)),
      basisTNI A ∧ prob A = 1 ∧ 1/2 ≤ fidelity A) : R ≤ cap (Fintype.card ι) := by
  by_contra! hl
  have hp := sub_pos.mpr hl
  obtain ⟨n,⟨z,A,ht,hs,hf⟩,hn⟩ := (h.and (tendsto_natCast_atTop_atTop
    (R:=ℝ) |>.eventually (eventually_gt_atTop (2/(R-cap (Fintype.card ι)))))).exists
  have H := output_bits hr A (by positivity) ht hs (by norm_num) hf
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ log_two_pos.ne',
    log_div (by norm_num) (by norm_num),log_one,zero_sub,neg_div,div_self log_two_pos.ne'] at H
  linarith [(div_lt_iff₀ hp).mp hn,Nat.lt_floor_add_one ((n:ℝ)*R)]

theorem three_party_ceiling : cap 3 = tripartiteUpper := by norm_num [cap,tripartiteUpper]

end
end S7
