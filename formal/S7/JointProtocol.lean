module

public import S7.WordOutput

/-! Lemma 3. From unflagged pure inputs and the assumed local flag isometries
to a trace-preserving one-message protocol on the physical laboratories. -/
@[expose] public section
namespace S7
open Finset Filter Topology Real InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {r : ℕ} {R : Receivers i r} (A : ν → Letter R)

variable (P : ∀ t, Preparation (A t)) {M : ℕ} {ε : ℝ}

def JointProtocol (M : ℕ) (ε : ℝ) :=
  let x := pureSource A P
  let y := jointIdeal A M
  ∃ D : Channel (Transcript (Alphabet A) M × Unit) (Residual A) (LocalOutput A M),
    Executes 1 D ∧ TraceWithin (push D (rankOne ℂ x x)) (rankOne ℂ y y) ε ∧
    ∀ ρ η, TraceWithin ρ (rankOne ℂ x x) η → TraceWithin (push D ρ) (rankOne ℂ y y) (η+ε)

theorem execute_recovery (hm : 0 < M) (h : JointRecovery A M ε) :
    JointProtocol A P M ε := by
  obtain ⟨B,hB,he,_⟩ := h
  let Y := distributeLabels A M
  let D := serial (afterEmbedding (prepareFlags A P) B) (asChannel Y)
  let x := pureSource A P
  let y := jointIdeal A M
  have hx : ‖x‖ = 1 := pure_source_unit A P
  have hy : ‖y‖ = 1 := by
    let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
    rw [show y = _ from (distribute_target A M).symm,LinearIsometry.norm_map]
    exact recovered_unit _ (residual_unit A)
  have hh : Close (vectorState x ∘ pull D) (vectorState y) ε := by
    have hh := close_channel (asChannel Y) he
    rw [asChannel_eval] at hh
    unfold D x y
    rw [serial_eval,embed_eval,prepare_applied,← distribute_target]
    exact hh
  refine ⟨D,word_executes (bins_local A P hB),?_,fun _ _ => trace_transfer D hy hh⟩
  have hp := (isStarProjection_rankOne_self (𝕜:=ℂ) hx).nonneg
  have ht : trState (rankOne ℂ x x) 1 = 1 := by rw [trace_pure,vector_one,hx,one_pow]
  rw [← zero_add ε]
  refine trace_transfer D hy hh ⟨hp,ht,hp,ht,?_,?_⟩
  · rw [sub_self]; exact IsSelfAdjoint.zero _
  exact (close_trace_iff _ rfl _).mp (fun _ _ _ => by simp)

theorem joint_protocol_integer (hm : 0 < M) (hM : M ≤ symbols A) (a : Fin r → ℝ) :
    JointProtocol A P M (binError A M a) :=
  execute_recovery A P hm (recovery_integer A hm hM a)

theorem joint_protocol_one : JointProtocol A P 1 0 :=
  execute_recovery A P (by decide) (recovery_one A)

omit [DecidableEq ν] in
theorem joint_protocol_liminf [NeZero r] (t : ∀ N : ℕ, Fin N → ν) {y : ℝ} (hy : 0 ≤ y)
    (hl : y < liminf (leastCredit A t) atTop) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, JointProtocol (fun u => A (t N u)) (fun u => P (t N u))
        (2^⌊(N:ℝ)*y⌋₊) (e N) := by
  obtain ⟨e,he,h⟩ := recovery_liminf A t hy hl
  refine ⟨e,he,?_⟩
  filter_upwards [h] with N hh
  exact execute_recovery _ _ (by positivity) hh

end
end S7
