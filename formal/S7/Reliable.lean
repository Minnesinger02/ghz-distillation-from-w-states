module

public import S7.Adaptive

/-! The finite-error and asymptotic consequences for an adaptive
laboratory protocol. Only unit mass on W itself is needed. -/
@[expose] public section
namespace S7
open Real Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ} {ε : ℝ}

def Wprotocol (ι : Type) [Fintype ι] [DecidableEq ι] (n d : ℕ) (ε : ℝ) :=
  ∃ ρ : QState (OutSpace ι d), FromW n ρ ∧ ρ 1 = 1 ∧ Close ρ (vectorState (target ι d)) ε

theorem protocol_bits (hr : 3 ≤ Fintype.card ι) (hd : 0 < d)
    (h : Wprotocol ι n d ε) (he : ε < 1) :
    log d / log 2 ≤ n * cap (Fintype.card ι) - log (1-ε)/log 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ρ,hρ,h1,hc⟩ := h
  have hu := sub_pos.mpr he
  have hf : 1-ε ≤ ρ (targetTest ι d) := close_target (target_unit hd) hc
  have hh := adaptive_overlap hr hd hρ (h1 ▸ zero_lt_one)
  rw [h1,one_mul,div_one,le_div_iff₀ (by positivity)] at hh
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

def ReliableW (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, Wprotocol ι n (2^⌊(n:ℝ)*R⌋₊) (e n)

theorem adaptive_ceiling (hr : 3 ≤ Fintype.card ι) {R : ℝ} (h : ReliableW ι R) :
    R ≤ cap (Fintype.card ι) := by
  obtain ⟨_,e,he,hp⟩ := h
  by_contra! hlt
  have ht := sub_pos.mpr hlt
  obtain ⟨n,⟨hs,hh⟩,hn⟩ := ((hp.and (he.eventually (gt_mem_nhds
    (show (0:ℝ)<1/2 by norm_num)))).and (tendsto_natCast_atTop_atTop
      (R:=ℝ) |>.eventually (eventually_gt_atTop (2/(R-cap (Fintype.card ι)))))).exists
  have H := protocol_bits hr (by positivity) hs (by linarith)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ log_two_pos.ne'] at H
  have hl := log_le_log (show 0 < (1:ℝ)/2 by norm_num) (show 1/2 ≤ 1-e n by linarith)
  rw [log_div (by norm_num) (by norm_num),log_one] at hl
  have ha : -1 ≤ log (1-e n)/log 2 := (le_div_iff₀ log_two_pos).mpr (by linarith)
  linarith [(div_lt_iff₀ ht).mp hn,Nat.lt_floor_add_one ((n:ℝ)*R)]

theorem adaptive_supremum (hr : 3 ≤ Fintype.card ι) :
    sSup {R | ReliableW ι R} ≤ cap (Fintype.card ι) := by
  have h3 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  refine Real.sSup_le (fun R h => adaptive_ceiling hr h) ?_
  exact div_nonneg (log_nonneg (by linarith))
    (mul_nonneg (by linarith) log_two_pos.le)

end
end S7
