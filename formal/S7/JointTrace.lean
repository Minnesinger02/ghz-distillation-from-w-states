module

public import S7.Broadcast

/-! Error on the joint GHZ and residual registers, in the half trace
norm. The very same circuit acts on any perturbed, possibly entangled
density operator on the input space. -/
@[expose] public section
namespace S7
open Real InnerProductSpace
noncomputable section
variable {H G W E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype W] [Nonempty W] {n m r M : ℕ} {F : Fin r → Flags W E n m}

def TraceWithin (A B : H →L[ℂ] H) (ε : ℝ) :=
  0 ≤ A ∧ trState A 1 = 1 ∧ 0 ≤ B ∧ trState B 1 = 1 ∧
    ∃ h : IsSelfAdjoint (A-B), halfTraceNorm (A-B) h ≤ ε

theorem trace_transfer {T : Type} [Fintype T] (D : Channel T H G)
    {x : H} {y : G} {ε η : ℝ} (hy : ‖y‖ = 1)
    (he : Close (vectorState x ∘ pull D) (vectorState y) ε)
    {A : H →L[ℂ] H} (ha : TraceWithin A (rankOne ℂ x x) η) :
    TraceWithin (push D A) (rankOne ℂ y y) (η+ε) := by
  obtain ⟨hp,ht,_,ht',hs,hd⟩ := ha
  have h1 := push_pos D hp
  have h2 := (isStarProjection_rankOne_self (𝕜:=ℂ) hy).nonneg
  have h3 : trState (push D A) 1 = 1 := by
    rw [channel_trace,Function.comp_apply,pull_one,ht]
  have h4 : trState (rankOne ℂ y y) 1 = 1 := by rw [trace_pure,vector_one,hy,one_pow]
  have h5 := (IsSelfAdjoint.of_nonneg h1).sub (IsSelfAdjoint.of_nonneg h2)
  refine ⟨h1,h3,h2,h4,h5,(close_trace_iff h5 (h3.trans h4.symm) _).mp ?_⟩
  have h6 := (close_trace_iff hs (ht.trans ht'.symm) _).mpr hd
  rw [trace_pure] at h6
  rw [channel_trace,trace_pure]
  exact close_add (close_channel D h6) he

def Extracts (I : JointInput F (H →L[ℂ] H)) (x : W → H) (φ : H) (C : Controls W H r)
    (M : ℕ) (ε : ℝ) :=
  let v := flagged x
  let y := recoveredTarget (Fin M) r φ
  ∃ D : Broadcast W H r M, UsesBins I C D ∧
    Close (vectorState v ∘ pull D) (vectorState y) ε ∧
    ∀ A η, TraceWithin A (rankOne ℂ v v) η →
      TraceWithin (push D A) (rankOne ℂ y y) (η+ε)

variable {I : JointInput F (H →L[ℂ] H)} (x : W → H) (φ : H) (C : Controls W H r)
    (hv : ∀ w, I.ρ w = vectorState (x w))
    (hc : ∀ w, correct C w (fun _ => w) (x w) = φ)

include hv hc in
theorem extract_code (hm : 0 < M) {ε : ℝ} (h : HasCode I M ε) : Extracts I x φ C M ε := by
  have hφ : ‖φ‖ = 1 := by
    obtain ⟨w⟩ : Nonempty W := inferInstance
    have hx := I.norm w
    rw [hv,vector_one] at hx
    rw [← hc w,LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg (x w)]
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨A,ha,he⟩ := broadcast_close x φ C hv hc hm h
  exact ⟨A,ha,he,fun _ _ => trace_transfer A (recovered_unit _ hφ) he⟩

include hv hc in
theorem joint_exact : Extracts I x φ C 1 0 :=
  extract_code x φ C hv hc (by decide) (announce_word I)

include hv hc in
theorem joint_trace [DecidableEq W] [FiniteDimensional ℂ E]
    (a : Fin r → ℝ) (hm : 0 < M) (hM : M ≤ Fintype.card W) :
    Extracts I x φ C M (((Fintype.card W%M:ℕ):ℝ)/Fintype.card W + √(2*decodeFee F a M)) :=
  extract_code x φ C hv hc hm (code_bins I a hm hM)

end
end S7
