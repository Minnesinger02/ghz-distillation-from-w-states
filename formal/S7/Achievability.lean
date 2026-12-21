module

public import S7.Realization

/-! The fixed-broadcast part of Theorem 1. The protocol delivers
at least floor(NR) binary GHZ digits and the residual systems, with a
single half trace norm estimate on all these registers together. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section

def initial (p : ℕ) : Fin p → ℝ := fun _ => 1/(p:ℝ)

theorem initial_mass {p : ℕ} (hp : 0 < p) : ∑ i, initial p i = 1 := by
  simp only [initial,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast hp.ne')

theorem initial_valid {p : ℕ} (hp : 0 < p) : Valid univ (initial p) := by
  exact ⟨fun _ _ => by unfold initial; positivity,(initial_mass hp).le⟩

theorem initial_vector {p : ℕ} (hp : 0 < p) : psi (initial p) =
    ∑ i, EuclideanSpace.single (excited i) (↑(√(1/(p:ℝ))) : ℂ) := by
  rw [psi,initial_mass hp,sub_self,sqrt_zero,Complex.ofReal_zero,wKet]
  simp [initial]

def FixedBroadcast (p : ℕ) (R : ℝ) :=
  ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ (m : ℕ) (c : Fin p → ℝ), ⌊(N:ℝ)*R⌋₊ ≤ m ∧
      DeliversTrace (copies N (initial p)) (copies N c) (p-1) k m (e N)

theorem reliable_distillation {p : ℕ} (hp : 3 ≤ p) {R : ℝ} (_hr : 0 ≤ R) (hu : R < rate p) :
    FixedBroadcast p R := by
  obtain _|b := p
  · omega
  have hb : 2 ≤ b := by omega
  have hh : ∃ g ∈ scheduleRates b, R < g := by
    by_contra! hn
    have hv := (grid_optimal hb).2.2 (show R ∈ upperBounds (scheduleRates b) from
      fun _ hg => hn _ hg)
    exact hu.not_ge (by simpa using hv)
  obtain ⟨g,⟨c,h⟩,hg⟩ := hh
  obtain ⟨k,e,he,hs⟩ := schedule_realization (by omega) h hg
  refine ⟨k,e,he,?_⟩
  filter_upwards [hs] with N hN
  obtain ⟨m,hm,hc⟩ := hN
  refine ⟨m,indexed (b+1) c,Nat.floor_le_of_le hm,?_⟩
  have ha : initial (b+1) = indexed (b+1) (fun _ => 1/((b:ℝ)+1)) := by
    funext i; simp [initial,indexed]
  have hv := initial_valid (show 0 < b+1 by omega)
  rw [← ha] at hc
  exact delivers_trace (fun _ => hv) hc

end
end S7
