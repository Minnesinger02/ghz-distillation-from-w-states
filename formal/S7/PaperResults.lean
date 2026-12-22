module

public import S7.PoolOptimum
public import S7.ShortProtocol
public import S7.SeparateSteps
public import S7.ModelInterval
public import S7.UniformExecution
public import S7.LocalLoss
public import S7.JointProtocol
public import S7.GridInfimum
public import S7.StageAttained

/-! Top-level statements of the paper. The equality for the instrument
recursion and the lower bound for unrestricted reliable conversion are
kept separate. Rates at these interfaces are in bits. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology Equiv
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000


theorem zero_output {ι ν : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype ν]
    [DecidableEq ν] {a : ν → ι → ℝ} (ha : ∀ t, Valid univ (a t)) :
    GHZProtocol (blockState a) 0 0 0 :=
  output_protocol (exact_output (delivers_trace ha (finish_delivers 0 a ha)) le_rfl)

theorem zero_reliable {b : ℕ} {a : Fin (b+1) → ℝ} (ha : Valid univ a) : LOCCRate a 0 := by
  refine ⟨le_rfl,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun n => ⟨0,?_⟩⟩
  simp only [mul_zero,Nat.floor_zero]
  exact zero_output fun _ => ha

theorem symmetric_results {b : ℕ} (hb : 2 ≤ b) :
    (∀ R : ℝ, 0 ≤ R → R < rate (b+1) →
      ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, GHZProtocol (inputW (b+1) n) k ⌊(n:ℝ)*R⌋₊ (e n)) ∧
    rate (b+1) ≤ Distillable (initial (b+1)) ∧
    Distillable (initial (b+1)) ≤ cap (b+1) ∧
    IsLUB (poolSymRates b) (rate (b+1)) := by
  have hp : 3 ≤ b+1 := by omega
  have hs := reliable_rate_interval hp
  rw [Nat.cast_add,Nat.cast_one] at hs
  refine ⟨fun R hR hr => reliable_protocol _ hp hR ?_,hs.1,hs.2,weighted_scope_theorem hb⟩
  simpa only [Nat.cast_add,Nat.cast_one] using hr

theorem tripartite_results :
    svw < 67/100 ∧ 67/100 < twoSweepBits ∧ twoSweepBits < rate 3 ∧
    68872187554086713/10^17 < rate 3 ∧ rate 3 < 68872187554086714/10^17 ∧
    IsLUB (poolSymRates 2) (rate 3) ∧
    rate 3 ≤ Distillable (initial 3) ∧ Distillable (initial 3) ≤ tripartiteUpper ∧
    rate 3 < tripartiteUpper := by
  have hs := reliable_rate_interval (p:=3) (by decide)
  rw [three_party_ceiling] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have h := weighted_scope_theorem (b:=2) (by decide)
  norm_num at h
  exact ⟨two_sweep_margin.1,two_sweep_margin.2.1,two_sweep_margin.2.2,
    three_rate_bracket.1,three_rate_bracket.2,h,hs.1,hs.2,open_interval⟩

theorem orbit_results {b : ℕ} (hb : 0 < b) {a : Fin (b+1) → ℝ} (ha : Valid univ a) :
    IsLUB (poolOrbitRates ha) (potential univ a/log 2) ∧
    potential univ a/log 2 ≤ ListDistillable (permute a) / ((b+1).factorial:ℝ) :=
  ⟨weighted_orbit_theorem hb ha,orbit_operational hb ha⟩

end
end S7
