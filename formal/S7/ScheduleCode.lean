module

public import S7.Blocks
public import S7.Residual
public import S7.Optimal

/-! Combining the integer targets and the actual finite code theorem.
This states exactly the spectral information needed at each step.
The word and Hilbert spaces may depend on the block length. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section
variable {E A W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype W] {n m r : ℕ}

omit [PartialOrder A] [StarOrderedRing A] in
theorem seq_one : seqOp r (fun _ => (1:A)) = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [seqOp,ih,one_mul]

omit [StarOrderedRing A] in
theorem announce_word {F : Fin r → Flags W E n m} (I : JointInput F A) :
    HasCode I 1 0 := by
  let L := Fintype.card W
  obtain ⟨u⟩ : Nonempty (Fin (L/1) × Fin 1 ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by simp [L])
  let Λ := fun (_ : Fin (L/1)) (_ : Fin r) (_ : Fin 1) => (1 : E →L[ℂ] E)
  have he (b out) : branchOp I (Λ b) out = 1 := by
    simp only [branchOp,Λ,CFC.sqrt_one,map_one,seq_one]
  refine ⟨u,Λ,fun _ _ _ => zero_le_one,fun _ _ => by simp [Λ],?_,?_⟩
  · intro b
    simp only [he,star_one,one_mul,Fintype.sum_unique]
  have herr (b : Fin (L/1)) (x : Fin 1 → W) : coherentError I (Λ b) x = 0 := by
    unfold coherentError realOverlap
    simp_rw [he,I.norm,avg_const,sub_self,mul_zero,sqrt_zero]
  simp only [herr,mul_zero,sum_const_zero,Nat.mod_one,Nat.cast_zero,zero_div,add_zero,le_refl]

/-- The universal quantifiers allow different finite spectral and
global spaces at every step and block length. s is in nats and c in bits. -/
def StepGuarantee (r N M : ℕ) (c V ε : ℝ) : Prop :=
  ∀ {W E A : Type} [Fintype W] [DecidableEq W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n m : ℕ} {F : Fin r → Flags W E n m} (I : JointInput F A) (s : Fin r → ℝ),
    2 ≤ Fintype.card W → N*c*log 2 ≤ log (Fintype.card W) →
    (∀ j, N*c*log 2 ≤ s j) → (∀ j, moment (F j) (s j) ≤ N*V) → HasCode I M ε

theorem step_guarantee {c y : ℝ} (r : ℕ) (V : ℝ) (hy : 0 ≤ y) (hm : y = 0 ∨ y < c) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, 0 < N → StepGuarantee r N (2^⌊N*y⌋₊) c V (e N) := by
  rcases hm with h0|h0
  · refine ⟨fun _ => 0,tendsto_const_nhds,fun N _ => ?_⟩
    simp only [h0,mul_zero,Nat.floor_zero,pow_zero]
    intro W E A _ _ _ _ _ _ _ _ _ n m F I s _ _ _ _
    exact announce_word I
  let d := (c-y)*log 2/2
  have hd : 0 < d := half_pos (mul_pos (sub_pos.mpr h0) log_two_pos)
  refine ⟨fun N => finiteError r N V d,vanishing_error r V hd,?_⟩
  intro N hN W E A _ _ _ _ _ _ _ _ _ n m F I s hL hl hs hv
  have h : log ((2^⌊N*y⌋₊:ℕ):ℝ) + 2*N*d ≤ N*c*log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    unfold d
    linarith only [mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hy)) log_two_pos.le]
  exact block_code I s hN hd (by positivity) hL (h.trans hl) (fun j => h.trans (hs j)) hv

theorem reliable_schedule {b : ℕ} (hb : 2 ≤ b) (V : ℝ) {R : ℝ}
    (hr : 0 ≤ R) (hu : R < rate ((b:ℝ)+1)) :
    ∃ (q : ℕ) (y : ℕ × ℕ → ℝ) (e : ℕ × ℕ → ℕ → ℝ), 2 ≤ q ∧
      Tendsto (fun N => ∑ i ∈ steps b q, e i N) atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ⌊(N:ℝ)*R⌋₊ ≤ (∑ i ∈ steps b q, ⌊N*y i⌋₊) ∧
        ∀ i ∈ steps b q, StepGuarantee b N (2^⌊N*y i⌋₊) (stepCredit hb q i) V (e i N) := by
  classical
  obtain ⟨q,y,hq,hy,ht⟩ := schedule_integer_targets hb hr hu
  have h (i : ℕ × ℕ) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (i ∈ steps b q → ∀ N : ℕ, 0 < N →
        StepGuarantee b N (2^⌊N*y i⌋₊) (stepCredit hb q i) V (e N)) := by
    by_cases hi : i ∈ steps b q
    · obtain ⟨e,he,hs⟩ := step_guarantee b V (hy i hi).1 (hy i hi).2
      exact ⟨e,he,fun _ => hs⟩
    exact ⟨fun _ => 0,tendsto_const_nhds,fun h => (hi h).elim⟩
  choose e he hs using h
  refine ⟨q,y,e,hq,?_,?_⟩
  · simpa using tendsto_finsetSum (steps b q) (f:=e) (a:=fun _ => 0) (fun i _ => he i)
  filter_upwards [ht,eventually_gt_atTop 0] with N hn hp
  exact ⟨hn,fun i hi => hs i hi N hp⟩

end
end S7
