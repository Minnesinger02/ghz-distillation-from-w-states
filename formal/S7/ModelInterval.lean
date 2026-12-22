module

public import S7.ReliableInterval

/-! Changing protocol conventions. The interval holds for any model that
contains the finite local constructions and whose outputs have either a
product Kraus certificate or an integrable adaptive realization. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {p n m k : ℕ} {ε R : ℝ}

def ProductOutput (p n m : ℕ) (ε : ℝ) :=
  ∃ (Z : Type) (_ : Fintype Z) (K : Z → RecordMap p n (2^m))
    (L : Z → Fin p → Wire (QWord n) (Fin (2^m))),
    (∀ z, ProductAction (K z) (L z)) ∧
    (∑ z, (ContinuousLinearMap.adjoint (K z)).comp (K z)) ≤ 1 ∧
    eventProbability K = 1 ∧ Close (trState (successDensity K))
      (vectorState (target (Fin p) (2^m))) ε

theorem finite_output_product (h : GHZProtocol (inputW p n) k m ε) :
    ProductOutput p n m ε := by
  obtain ⟨Z,_,D,ρ,⟨L,_,hL⟩,hρ,_,ht,_,ht',hs,he⟩ := h
  have hh : trState (successDensity D.K) = trState ρ := by
    funext T
    rw [success_density_obs,hρ,Function.comp_apply,pull_vector]
  refine ⟨Z,_,D.K,L,hL,D.complete.le,by rw [eventProbability,hh,ht],?_⟩
  have h := (close_trace_iff hs (ht.trans ht'.symm) ε).mpr he
  rw [trace_pure] at h
  rwa [hh]

def OuterOutput (p n m : ℕ) (ε : ℝ) :=
  ProductOutput p n m ε ∨ PreparedW (Fin p) n (2^m) ε

theorem outer_output_bits (hp : 3 ≤ p) (h : OuterOutput p n m ε) (he : ε < 1) :
    (m:ℝ) ≤ n * cap p - log (1-ε)/log 2 := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
  have hr : 3 ≤ Fintype.card (Fin p) := by simpa
  suffices log ((2^m:ℕ):ℝ)/log 2 ≤ (n:ℝ)*cap (Fintype.card (Fin p)) - log (1-ε)/log 2 by
    rwa [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ log_two_pos.ne',
      Fintype.card_fin] at this
  rcases h with ⟨Z,_,K,L,hL,ht,hp',hc⟩|h
  · have hF : 1-ε ≤ conditionalSquared K := by
      have ht' : 1-ε ≤ trState (successDensity K) (targetTest (Fin p) (2^m)) :=
        close_target (target_unit (by positivity)) hc
      simpa [conditionalSquared,eventConditional,hp'] using ht'
    obtain ⟨h₁,h₂⟩ := event_mass (by omega : 0 < p) hL
    exact output_bits hr _ (by positivity) (tni_columns hL ht) (h₁.symm.trans hp')
      (sub_pos.mpr he) (hF.trans_eq h₂)
  exact protocol_bits hr (by positivity) (prepared_output (by positivity) h) he

def modelRates (S : ℕ → ℕ → ℝ → Prop) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, S n ⌊(n:ℝ)*R⌋₊ (e n)}

theorem model_interval (hp : 3 ≤ p) (S : ℕ → ℕ → ℝ → Prop)
    (hin : ∀ n k m ε, GHZProtocol (inputW p n) k m ε → S n m ε)
    (hout : ∀ n m ε, S n m ε → OuterOutput p n m ε) :
    rate p ≤ sSup (modelRates S) ∧ sSup (modelRates S) ≤ cap p := by
  have hb (R : ℝ) (h : R ∈ modelRates S) : R ≤ cap p := by
    obtain ⟨_,e,he,h⟩ := h
    by_contra! hl
    have ht := sub_pos.mpr hl
    obtain ⟨n,⟨hs,hh⟩,hn⟩ := ((h.and (he.eventually (gt_mem_nhds
      (show (0:ℝ)<1/2 by norm_num)))).and (tendsto_natCast_atTop_atTop
      (R:=ℝ) |>.eventually (eventually_gt_atTop (2/(R-cap p))))).exists
    have H := outer_output_bits hp (hout _ _ _ hs) (by linarith)
    have hlog := log_le_log (show 0 < (1:ℝ)/2 by norm_num) (show 1/2 ≤ 1-e n by linarith)
    rw [log_div (by norm_num) (by norm_num),log_one] at hlog
    have ha : -1 ≤ log (1-e n)/log 2 := (le_div_iff₀ log_two_pos).mpr (by linarith)
    linarith [(div_lt_iff₀ ht).mp hn,Nat.lt_floor_add_one ((n:ℝ)*R)]
  have hi (R : ℝ) (hR : 0 ≤ R) (hu : R < rate p) : R ∈ modelRates S := by
    obtain ⟨k,e,he,h⟩ := reliable_protocol p hp hR hu
    exact ⟨hR,e,he,h.mono (fun _ hn => hin _ k _ _ hn)⟩
  exact ⟨lower_of_strict ⟨_,hb⟩ (fun _ h => h.1) hi,
    csSup_le ⟨0,hi _ le_rfl (rate_strict_pos (by exact_mod_cast hp))⟩ hb⟩

end
end S7
