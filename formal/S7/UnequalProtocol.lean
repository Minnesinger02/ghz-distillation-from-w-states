module

public import S7.UnequalOptimal
public import S7.Achievability

/-! Corollary 4 realized as concrete multi-round quantum circuits on the
physical qubits, delivering GHZ bits and retained residual registers
within vanishing half trace norm. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section

def extendNat {r : ℕ} (a : Fin r → ℝ) : ℕ → ℝ :=
  fun j => if h : j < r then a ⟨j, h⟩ else 0

theorem indexed_extendNat {r : ℕ} (a : Fin r → ℝ) :
    indexed r (extendNat a) = a := by
  funext j
  simp [indexed, extendNat, j.isLt]

theorem extendNat_valid {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) :
    Valid (range r) (extendNat a) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have hlt : j < r := mem_range.mp hj
    simpa [extendNat, hlt] using ha.nn ⟨j, hlt⟩ (mem_univ _)
  · have hsum : (∑ j ∈ range r, extendNat a j) = ∑ j : Fin r, a j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by simp [extendNat, j.isLt]
    rw [hsum]
    exact ha.norm

theorem low_extendNat {b : ℕ} (a : Fin (b + 1) → ℝ) :
    low (range (b + 1)) (extendNat a) = low univ a := by
  have hne : (univ : Finset (Fin (b + 1))).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨⟨j₀, _, hj₀⟩, hle⟩ := low_spec hne a
  apply low_eq
  · intro k hk
    have hlt : k < b + 1 := mem_range.mp hk
    simpa [extendNat, hlt] using hle ⟨k, hlt⟩ (mem_univ _)
  · refine ⟨j₀.val, mem_range.mpr j₀.isLt, ?_⟩
    simpa [extendNat, j₀.isLt] using hj₀

theorem sepVal_extendNat {b : ℕ} (a : Fin (b + 1) → ℝ) :
    sepVal (range (b + 1)) (extendNat a) = sepVal univ a := by
  unfold sepVal
  have hsum : (∑ j ∈ range (b + 1), extendNat a j) = ∑ j : Fin (b + 1), a j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp [extendNat, j.isLt]
  rw [card_range, card_univ, Fintype.card_fin, hsum, low_extendNat]

def FixedBroadcastFrom {b : ℕ} (a : Fin (b + 1) → ℝ) (R : ℝ) :=
  ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ (m : ℕ) (c : Fin (b + 1) → ℝ), ⌊(N : ℝ) * R⌋₊ ≤ m ∧
      DeliversTrace (copies N a) (copies N c) b k m (e N)

theorem unequal_distillation {b : ℕ} (hb : 2 ≤ b) {a : Fin (b + 1) → ℝ}
    (ha : Valid univ a) {R : ℝ} (_hR : 0 ≤ R) (hu : R < sepVal univ a) :
    FixedBroadcastFrom a R := by
  have hva := extendNat_valid ha
  rw [← sepVal_extendNat a] at hu
  have hh : ∃ g ∈ {g | ∃ c, Schedule (range (b + 1)) (extendNat a) c g}, R < g := by
    by_contra! hn
    have hv := (unequal_optimal hb hva).2
      (show R ∈ upperBounds {g | ∃ c, Schedule (range (b + 1)) (extendNat a) c g}
        from fun _ hg => hn _ hg)
    exact hu.not_ge hv
  obtain ⟨g, ⟨c, hsch⟩, hg⟩ := hh
  obtain ⟨k, e, he, hs⟩ := schedule_realization (by omega) hsch hg
  refine ⟨k, e, he, ?_⟩
  filter_upwards [hs] with N hN
  obtain ⟨m, hm, hd⟩ := hN
  rw [indexed_extendNat a] at hd
  exact ⟨m, indexed (b + 1) c, Nat.floor_le_of_le hm, delivers_trace (fun _ => ha) hd⟩

end
end S7
