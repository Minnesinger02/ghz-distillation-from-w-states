module

public import S7.HistoryPool

/-! Theorem 2 and Corollary 9 with real splitting of classes and unrestricted
regrouping of independent residual factors. Credits and rates are in bits. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

def poolSymRates (b : ℕ) : Set ℝ :=
  {R | ∃ (N : ℕ) (_ : 0 < N) (g : ℝ),
    PoolRun (b+1) (stock fun _ : Fin N => wPhysFactor (initial_valid (Nat.succ_pos b))) 0 g ∧
      R = g / N}

def poolOrbitRates {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : Set ℝ :=
  {R | ∃ (N : ℕ) (_ : 0 < N) (g : ℝ),
    PoolRun r (stock fun p : Fin N × Perm (Fin r) => wPhysFactor (perm_valid ha p.2)) 0 g ∧
      R = g / ((N : ℝ) * (Fintype.card (Perm (Fin r)) : ℝ))}

theorem weighted_scope_theorem {b : ℕ} (hb : 2 ≤ b) :
    IsLUB (poolSymRates b) (rate ((b:ℝ)+1)) := by
  have hr : 2 ≤ b+1 := by omega
  have hr' : 2 ≤ (univ : Finset (Fin (b+1))).card := by simpa using hr
  constructor
  · rintro R ⟨N,hN,g,h,rfl⟩
    have hh := pool_initial_bound hr (s:=fun _ : Fin N => startState (initial_valid (Nat.succ_pos b)))
      (fun _ => wPhysFactor_representable _) h
    have hpot : potential univ (initial (b+1)) = rate ((b:ℝ)+1)*log 2 := by
      have heval : initial (b+1) =
          (fun _ : Fin (b+1) => 1 / ((univ : Finset (Fin (b+1))).card:ℝ)) := by
        funext _; simp [initial]
      rw [heval,potential_W hr']
      simp
    simp only [startState,hpot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [div_le_iff₀ (show (0:ℝ) < N by positivity)]
    exact le_of_mul_le_mul_right (by linarith) log_two_pos
  intro U hU
  apply (history_scope_theorem hb).2
  rintro R ⟨N,hN,g,h,rfl⟩
  exact hU ⟨N,hN,g,history_pool h,rfl⟩

theorem weighted_orbit_theorem {b : ℕ} (hb : 0 < b) {a : Fin (b+1) → ℝ}
    (ha : Valid univ a) : IsLUB (poolOrbitRates ha) (potential univ a/log 2) := by
  have hr : 2 ≤ b+1 := by omega
  constructor
  · rintro R ⟨N,hN,g,h,rfl⟩
    have hh := pool_initial_bound hr (s:=fun p : Fin N × Perm (Fin (b+1)) =>
      startState (perm_valid ha p.2)) (fun _ => wPhysFactor_representable _) h
    simp only [startState,perm_potential,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul] at hh
    have hp : (0:ℝ) < N * (Fintype.card (Perm (Fin (b+1))) : ℝ) := by
      exact mul_pos (by exact_mod_cast hN) (by exact_mod_cast Fintype.card_pos)
    rw [le_div_iff₀ log_two_pos,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (potential univ a)]
    exact hh
  intro U hU
  apply (history_orbit_optimal_bits hb ha).2
  rintro R ⟨N,hN,g,h,rfl⟩
  exact hU ⟨N,hN,g,history_pool h,rfl⟩

end
end S7
