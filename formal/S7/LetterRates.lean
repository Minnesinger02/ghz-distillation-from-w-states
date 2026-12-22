module

public import S7.DimensionBound

/-! Real-valued operational suprema for unequal inputs and complete orbits.
Repeated permutations are deliberately counted with multiplicity. -/
@[expose] public section
namespace S7
open Real Finset Filter Topology Equiv
noncomputable section
set_option maxHeartbeats 700000

variable {b m n k : ℕ} {ν U : Type} [Fintype ν] [DecidableEq ν] [Fintype U] [DecidableEq U]
    {ε R : ℝ} {a : Fin (b+1) → ℝ}

theorem dimension_bits (hb : 0 < b) {x : DataSpace (Fin (b+1)) ν} (hx : ‖x‖ = 1)
    (h : GHZProtocol x k m ε) (he : ε ≤ 1/2) : m ≤ Fintype.card ν * (b+1) + 1 := by
  obtain ⟨Z,_,D,ρ,hD,hρ,_,ht,_,ht',hs,hc⟩ := h
  have hf := (close_trace_iff hs (ht.trans ht'.symm) ε).mpr hc
  rw [hρ,trace_pure] at hf
  have h₁ := close_target (target_unit (ι:=Fin (b+1)) (d:=2^m) (by positivity)) hf
  have h₂ := dimension_bound hb (by positivity : 0 < 2^m) hD x hx
  have h₃ : ((2^m:ℕ):ℝ) * (1/2) ≤ Fintype.card (Fin (b+1) → ν → Bit) :=
    (mul_le_mul_of_nonneg_left (le_trans (show (1:ℝ)/2 ≤ 1-ε by linarith) h₁)
      (by positivity : 0 ≤ ((2^m:ℕ):ℝ))).trans h₂
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,← pow_mul] at h₃
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℕ) < 2)).mp
  rw [pow_succ]
  exact_mod_cast (show ((2^m:ℕ):ℝ) ≤ ((2^(Fintype.card ν*(b+1)):ℕ):ℝ)*2 by linarith)

theorem finite_bound_limit {r : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)*R⌋₊ ≤ n*r+1) : R ≤ r := by
  by_contra! hR
  have hp := sub_pos.mpr hR
  obtain ⟨n,hn,hn'⟩ := (h.and (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually
    (eventually_gt_atTop (2/(R-r))))).exists
  have he : (⌊(n:ℝ)*R⌋₊:ℝ) ≤ (n:ℝ)*r+1 := by exact_mod_cast hn
  linarith [(div_lt_iff₀ hp).mp hn',Nat.lt_floor_add_one ((n:ℝ)*R)]

theorem letter_ceiling (hb : 0 < b) (ha : Valid univ a) (h : LOCCRate a R) :
    R ≤ ((b+1:ℕ):ℝ) := by
  obtain ⟨_,e,he,hp⟩ := h
  apply finite_bound_limit
  filter_upwards [hp,he.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn he'
  obtain ⟨k,hk⟩ := hn
  simpa only [Fintype.card_fin] using dimension_bits hb
    (block_unit (copies n a) (fun _ => ha)) hk he'.le

theorem list_ceiling (hb : 0 < b) {u : U → Fin (b+1) → ℝ}
    (hu : ∀ t, Valid univ (u t)) (h : ReliableRate u R) :
    R ≤ ((Fintype.card U*(b+1):ℕ):ℝ) := by
  obtain ⟨_,e,he,hp⟩ := h
  apply finite_bound_limit
  filter_upwards [hp,he.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn he'
  obtain ⟨k,hk⟩ := hn
  have h₁ := dimension_bits hb (block_unit (repeatList u n) (fun t => hu t.1)) hk he'.le
  rwa [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm (Fintype.card U),Nat.mul_assoc] at h₁

theorem unequal_operational (hb : 2 ≤ b) (ha : Valid univ a) :
    sepVal univ a ≤ Distillable a := by
  refine lower_of_strict ⟨_, fun _ h => letter_ceiling (by omega : 0 < b) ha h⟩
    (fun _ h => h.1) (fun _ hR hu => unequal_reliable hb ha hR hu)

theorem orbit_operational (hb : 0 < b) (ha : Valid univ a) :
    potential univ a / log 2 ≤ ListDistillable (permute a) / ((b+1).factorial:ℝ) := by
  have hp : (0:ℝ) < (b+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ hp]
  refine lower_of_strict ⟨_,fun _ h => list_ceiling hb (fun σ => perm_valid ha σ) h⟩
    (fun _ h => h.1) ?_
  intro R hR hu
  apply orbit_reliable hb ha hR
  rw [Fintype.card_perm,Fintype.card_fin]
  rw [div_mul_eq_mul_div,lt_div_iff₀ log_two_pos] at hu
  rwa [mul_comm (potential univ a)] at hu

end
end S7
