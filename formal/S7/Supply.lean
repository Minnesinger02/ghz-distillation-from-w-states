module

public import S7.Wiring
public import S7.UniformProtocol

/-! Supply all n inputs, partition the positions in each laboratory, and
discard only the unused positions. The resulting channel is complete on
every vector, including vectors entangled across the partition. -/
@[expose] public section
namespace S7
open Finset Real Equiv InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000

variable {ι ν U V : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {n m r k : ℕ} {ε : ℝ}

def supply (ι : Type) [Fintype ι] [DecidableEq ι] (e : (U ⊕ V) ≃ ν) :
    Channel (Config ι V) (DataSpace ι ν) (DataSpace ι U) where
  K z := LinearMap.toContinuousLinearMap {
    toFun x := splitData ι e x z
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  complete := by
    apply complete_of_norms
    intro x
    exact (PiLp.norm_sq_eq_of_L2 _ (splitData ι e x)).symm.trans
      (congrArg (fun t : ℝ => t^2) (LinearIsometry.norm_map (splitData ι e) x))

theorem supply_state (e : (U ⊕ V) ≃ ν) (a : ν → ι → ℝ) (ha : ∀ t, Valid univ (a t)) :
    vectorState (blockState a) ∘ pull (supply ι e) = vectorState (blockState (leftData e a)) := by
  have hv : ‖blockState (rightData e a)‖ = 1 := block_unit _ fun _ => ha _
  have he (z : Config ι V) : (supply ι e).K z (blockState a) =
      blockState (rightData e a) z • blockState (leftData e a) := by
    change splitData ι e (blockState a) z = _
    rw [split_state e a hv]
    rfl
  funext M
  rw [Function.comp_apply,pull_vector]
  simp only [he,vector_rescale,← sum_mul,← PiLp.norm_sq_eq_of_L2,hv,one_pow,one_mul]

/-- Retain the physical allocation. The state equality is tested against all
observables on the entire output, not just its diagonal entries. -/
def UsesPositions (e : (U ⊕ V) ≃ ν) (x : DataSpace ι ν) (r k m : ℕ)
    (ρ : OutSpace ι (2^m) →L[ℂ] OutSpace ι (2^m)) :=
  ∃ (j l : ℕ) (h : m+l=j) (Z G : Type) (_ : Fintype Z)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (_ : FiniteDimensional ℂ G) (D : Channel Z (DataSpace ι U) G) (S : Readout ι U j G),
    Wired ι U r k j D S ∧ trState ρ =
      vectorState x ∘ pull (serial (supply ι e) (serial D (readChannel S h)))

theorem supply_output (e : (U ⊕ V) ≃ ν) (a : ν → ι → ℝ) (ha : ∀ t, Valid univ (a t))
    (h : Produces (blockState (leftData e a)) r k m ε) :
    ∃ ρ, UsesPositions e (blockState a) r k m ρ ∧
      TraceWithin ρ (rankOne ℂ (target ι (2^m)) (target ι (2^m))) ε := by
  obtain ⟨ρ,⟨j,l,he,Z,G,_,_,_,_,_,D,S,hS,rfl⟩,hh⟩ := h
  refine ⟨_,⟨j,l,he,Z,G,_,_,_,_,_,D,S,hS,?_⟩,hh⟩
  rw [serial_eval,supply_state e a ha,channel_trace,trace_pure]

def Fitted (U : Type) [Fintype U] [DecidableEq U] (x : DataSpace ι (Fin n))
    (r k m : ℕ) (ε : ℝ) :=
  ∃ (e : (U ⊕ Fin (n-Fintype.card U)) ≃ Fin n), ∃ ρ, UsesPositions e x r k m ρ ∧
    TraceWithin ρ (rankOne ℂ (target ι (2^m)) (target ι (2^m))) ε

theorem fit_copies {a : ι → ℝ} (ha : Valid univ a) (hn : Fintype.card U ≤ n)
    (h : Produces (blockState fun _ : U => a) r k m ε) :
    Fitted U (blockState (copies n a)) r k m ε := by
  let e : (U ⊕ Fin (n-Fintype.card U)) ≃ Fin n := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hn])
  exact ⟨e,supply_output e (copies n a) (fun _ => ha) h⟩

/-- Theorem 6 with the actual n-copy input, only the requested GHZ output
and the terminal half trace norm, even when no complete code contributes. -/
def UniformOutput (b n : ℕ) (c C : ℝ) :=
  let r := (b:ℝ)+1
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
    (σ : α → Perm (Fin (b+1))) (w : α → ℝ), Fintype.card α ≤ (b+1)^3+1 ∧
    (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ BalancedOrders σ w ∧
    Fintype.card (Positions n w) ≤ n ∧
    ∃ k m : ℕ, k ≤ (b+1)^2 * sweepCount n r ∧
      n*rate r*(1-C*(r^3*log n/n)^((2:ℝ)/5)) ≤ (m:ℝ) ∧
      Fitted (Positions n w) (blockState (copies n (initial (b+1)))) b k m ((n:ℝ)^(-c))

theorem uniform_output {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → UniformOutput b n c C := by
  obtain ⟨C,hC,h⟩ := uniform_distillation hc
  refine ⟨C,hC,fun b n hb hn => ?_⟩
  obtain ⟨α,_,_,σ,w,hα,hw,hw',ho,hpos,k,m,d,hk,hm,he⟩ := h b n hb hn
  exact ⟨α,_,_,σ,w,hα,hw,hw',ho,hpos,k,m,hk,hm,
    fit_copies (initial_valid (by omega)) hpos (exact_output he le_rfl)⟩

end
end S7
