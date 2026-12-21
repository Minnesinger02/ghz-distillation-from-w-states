module

public import S7.RoleSegment
public import S7.OrbitOptimal

/-! Corollary 9 with physical circuits on the given orbit, retaining
each permutation as its own position. R is bits per full supplied list.
The optimization theorem uses nats per individual factor. -/
@[expose] public section
namespace S7
open Finset Real Equiv Filter Topology
noncomputable section
variable {b : ℕ} {a c : Fin (b+1) → ℝ} {g : ℝ}

theorem pooled_segment (hb : 0 < b) (h : Pooled a c g) :
    Valid univ c ∧ SegmentRate (permute a) (permute c) b
      ((Fintype.card (Perm (Fin (b+1))):ℝ)*g/b) := by
  induction h with
  | stop h =>
    rw [mul_zero,zero_div]
    exact ⟨h,zero_rate _ _⟩
  | move i ha hp hn hl he _ ih =>
    rw [mul_add,add_div]
    exact ⟨ih.1,rate_link (all_roles hb (i:=i) ⟨ha,hp,hn,hl,he⟩) ih.2⟩

theorem orbit_distillation (hb : 0 < b) (ha : Valid univ a) {R : ℝ}
    (hu : R*log 2 < (Fintype.card (Perm (Fin (b+1))):ℝ)*potential univ a) :
    ∃ (c : Fin (b+1) → ℝ) (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, ⌊N*R⌋₊ ≤ m ∧
        DeliversTrace (repeatList (permute a) N) (repeatList (permute c) N) b k m (e N) := by
  let L := (Fintype.card (Perm (Fin (b+1))):ℝ)
  have hl : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos
  have hp : 0 < (b:ℝ) := by positivity
  have hr : 2 ≤ Fintype.card (Fin (b+1)) := by rw [Fintype.card_fin]; omega
  have hs : ∃ g : ℝ, (∃ c, Pooled a c g) ∧ R*log 2 < L*g/b := by
    by_contra! hn
    have hh := (pooled_optimal ha hr).2 (show R*log 2*b/L ∈ upperBounds {g | ∃ c, Pooled a c g}
      from by
        rintro g hg
        rw [le_div_iff₀ hl,mul_comm g]
        exact (div_le_iff₀ hp).mp (hn g hg))
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,le_div_iff₀ hl] at hh
    exact hu.not_ge (le_of_mul_le_mul_left (by nlinarith only [hh] :
      (b:ℝ)*(L*potential univ a) ≤ b*(R*log 2)) hp)
  obtain ⟨g,⟨c,h⟩,hg⟩ := hs
  obtain ⟨hc,hy⟩ := pooled_segment hb h
  obtain ⟨k,e,he,hN⟩ := hy _ hg
  refine ⟨c,k,e,he,?_⟩
  filter_upwards [hN] with N hN
  obtain ⟨m,hm,hd⟩ := hN
  rw [← mul_assoc] at hm
  exact ⟨m,Nat.floor_le_of_le (le_of_mul_le_mul_right hm log_two_pos),
    segment_trace hd (fun t => perm_valid ha t.1) (fun t => perm_valid hc t.1) le_rfl⟩

end
end S7
