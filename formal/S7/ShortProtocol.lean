module

public import S7.ShortSweep
public import S7.ReliableInterval

/-! The 18-message example on n actual W states. Discard fewer than six
inputs, pool the six orders, and keep exactly the requested GHZ digits. -/
@[expose] public section
namespace S7
open Finset Real Equiv Filter Topology
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000


theorem short_protocol {R : ℝ} (hR : 0 ≤ R) (hu : R < twoSweepBits) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, GHZProtocol (inputW 3 n) 18 ⌊(n:ℝ)*R⌋₊ (e n) := by
  let d := 3*(twoSweepBits-R)
  have hd : 0 < d := mul_pos (by norm_num) (sub_pos.mpr hu)
  have hs : (6*R+d)*log 2 < 6*twoSweepBits*log 2 :=
    mul_lt_mul_of_pos_right (by unfold d; linarith) log_two_pos
  obtain ⟨e,he,h⟩ := short_rate _ hs
  have ht := Nat.tendsto_div_const_atTop (n:=6) (by decide)
  refine ⟨fun n => e (n/6),he.comp ht,?_⟩
  filter_upwards [ht.eventually h,(tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp ht).eventually
      (eventually_ge_atTop (6*R/d))] with n hn hR'
  let N := n/6
  obtain ⟨m,hm,hs'⟩ := hn
  have h₁ : (n:ℝ) ≤ 6*(N:ℝ)+6 := by exact_mod_cast (show n ≤ 6*N+6 by unfold N; omega)
  have h₂ : 6*R ≤ N*d := (div_le_iff₀ hd).mp hR'
  have h₃ : (N:ℝ)*(6*R+d) ≤ m := by
    apply le_of_mul_le_mul_right _ log_two_pos
    rwa [mul_assoc]
  have h₄ : ⌊(n:ℝ)*R⌋₊ ≤ m := Nat.floor_le_of_le
    (by linarith only [mul_le_mul_of_nonneg_right h₁ hR,h₂,h₃])
  let U := Perm (Fin 3) × Fin N
  have hU : Fintype.card U ≤ n := by
    norm_num [U,Fintype.card_prod,Fintype.card_perm,Nat.factorial]
    exact Nat.mul_div_le n 6
  have hv : ∀ _ : U, Valid univ (initial 3) := fun _ => initial_valid (by decide)
  have hw : ∀ _ : U, Valid univ (fun _ : Fin 3 => (0:ℝ)) :=
    fun _ => ⟨fun _ _ => le_rfl,by simp⟩
  have hseg : Segment (fun _ : U => initial 3) (fun _ : U => fun _ => 0) 2 18 m (e N) := hs'
  exact fitted_protocol (fit_copies (initial_valid (p:=3) (by decide)) hU
    (exact_output (segment_trace hseg hv hw le_rfl) h₄))

theorem eighteen_broadcasts :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, GHZProtocol (inputW 3 n) 18 ⌊(n:ℝ)*(67/100)⌋₊ (e n) :=
  short_protocol (by norm_num) two_sweep_margin.2.1

end
end S7
