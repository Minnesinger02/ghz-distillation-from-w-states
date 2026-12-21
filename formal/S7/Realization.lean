module

public import S7.StepRate

/-! Implement deterministic schedules in their given order, on the
actual qubits. The number of broadcasts is fixed before the block size.
Yield is counted in binary GHZ registers, with surplus registers kept. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section
variable {r : ℕ} {a c : ℕ → ℝ} {g R : ℝ}

def indexed (r : ℕ) (a : ℕ → ℝ) : Fin r → ℝ := fun j => a j.val

theorem index_valid (h : Valid (range r) a) : Valid univ (indexed r a) := by
  refine ⟨fun j _ => h.nn _ (mem_range.mpr j.isLt),?_⟩
  exact (Fin.sum_univ_eq_sum_range a r).trans_le h.norm

theorem index_party (a : ℕ → ℝ) (j : Fin r) :
    partyS univ (indexed r a) j = partyS (range r) a j.val := by
  rw [partyS,partyS,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_range.mpr j.isLt)]
  unfold indexed
  rw [Fin.sum_univ_eq_sum_range a]

theorem decrease_round (hr : 0 < r) (h : Decrease (range (r+1)) a c g)
    {y : ℝ} (hy : 0 ≤ y) (hm : y = 0 ∨ y < g) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, 0 < N → RoundAchieves (copies N (indexed (r+1) a))
        (copies N (indexed (r+1) c)) r ⌊N*y⌋₊ (e N) := by
  obtain ⟨j,hj,hp,hn,hl,hf⟩ := h.single
  let i : Fin (r+1) := ⟨j,mem_range.mp hj⟩
  have hs (k : Fin (r+1)) (hk : k ≠ i) : k.val ∈ (range (r+1)).erase j :=
    mem_erase.mpr ⟨fun he => hk (Fin.ext he),mem_range.mpr k.isLt⟩
  apply identical_round (restSites i) hr _ hy hm
  · intro k hk
    rw [index_party,index_party]
    exact (hf _ (hs k hk)).2
  exact ⟨index_valid h.start,hp,hn,hl,fun k hk => (hf _ (hs k hk)).1⟩

theorem schedule_realization (hr : 0 < r) (h : Schedule (range (r+1)) a c g) (hR : R < g) :
    ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N*R ≤ m ∧
      Delivers (copies N (indexed (r+1) a)) (copies N (indexed (r+1) c)) r k m (e N) := by
  induction h generalizing R with
  | @stop a ha =>
    refine ⟨0,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun N => ⟨0,?_,
      finish_delivers _ _ (fun _ => index_valid ha)⟩⟩
    simpa only [Nat.cast_zero] using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hR.le
  | @step a b c g l ha _ ih =>
    let d := (g+l-R)/3
    have hd : 0 < d := by unfold d; linarith
    let y := max 0 (g-d)
    have hy : y = 0 ∨ y < g := by
      rcases le_total (g-d) 0 with hl|hl
      · exact Or.inl (max_eq_left hl)
      exact Or.inr ((max_eq_right hl).trans_lt (sub_lt_self _ hd))
    obtain ⟨e,he,hb⟩ := decrease_round hr ha (le_max_left 0 (g-d)) hy
    obtain ⟨k,f,hf,hc⟩ := ih (sub_lt_self l hd)
    refine ⟨k+1,fun N => e N+f N,by simpa using he.add hf,?_⟩
    filter_upwards [hc,eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1/d))] with N hN hp hu
    obtain ⟨m,hm,hm'⟩ := hN
    refine ⟨_,?_,prepend_delivers (hb N hp) hm'⟩
    have hs : R+d ≤ y + (l-d) := by
      have hh : g-d ≤ y := le_max_right _ _
      unfold d at *
      linarith
    rw [Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N),hm,
      Nat.lt_floor_add_one ((N:ℝ)*y),(div_le_iff₀ hd).mp hu]

end
end S7
