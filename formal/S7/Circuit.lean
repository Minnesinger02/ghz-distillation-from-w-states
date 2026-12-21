module

public import S7.PartialRound

/-! Finite circuits for the weak-measurement protocol. The GHZ labels
are retained in their order of extraction. A register of size 2^m has
m binary digits at each laboratory. Residual data are retained too. -/
@[expose] public section
namespace S7
set_option synthInstance.maxSize 512
open Finset Real InnerProductSpace
noncomputable section
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

inductive Circuit (r : ℕ) : (ν → ι → ℝ) → (ν → ι → ℝ) → ℕ → ℕ →
    ∀ {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G], Channel Z (DataSpace ι ν) G → G → Prop where
  | finish (a : ν → ι → ℝ) (ha : ∀ t, Valid univ (a t)) :
      Circuit r a a 0 0 (asChannel (LinearIsometryEquiv.refl ℂ (DataSpace ι ν)).toLinearIsometry) (blockState a)
  | prepend {a b c : ν → ι → ℝ} {k m l : ℕ}
      {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G} {y : G}
      {A : RoundMap ι ν r m}
      (ha : LocalRound a b r m A) (hd : Circuit r b c k l D y) :
      Circuit r a c (k+1) (m+l) (serial A (keep r m D)) (addLabels r m G y)

  | selected {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
      (e : (U ⊕ V) ≃ ν) {a b c : ν → ι → ℝ} {k m l : ℕ}
      {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G} {y : G}
      {A : RoundMap ι U r m}
      (he : rightData e a = rightData e b)
      (ha : LocalRound (leftData e a) (leftData e b) r m A) (hd : Circuit r b c k l D y) :
      Circuit r a c (k+1) (m+l) (serial (someRound e A) (keep r m D)) (addLabels r m G y)

variable {a b c : ν → ι → ℝ} {r m k l : ℕ} {ε δ : ℝ}

theorem circuit_unit {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G} {y : G}
    (h : Circuit r a c k m D y) : ‖y‖ = 1 := by
  induction h with
  | finish a ha => exact block_unit a ha
  | prepend _ _ ih => rw [LinearIsometry.norm_map,ih]
  | selected _ _ _ _ ih => rw [LinearIsometry.norm_map,ih]

def Delivers (a c : ν → ι → ℝ) (r k m : ℕ) (ε : ℝ) :=
  ∃ (Z G : Type) (_ : Fintype Z) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
    (_ : CompleteSpace G) (_ : FiniteDimensional ℂ G) (D : Channel Z (DataSpace ι ν) G) (y : G),
    Circuit r a c k m D y ∧ Close (vectorState (blockState a) ∘ pull D) (vectorState y) ε

theorem finish_delivers (r : ℕ) (a : ν → ι → ℝ) (h : ∀ t, Valid univ (a t)) :
    Delivers a a r 0 0 0 := by
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    _,_,Circuit.finish a h,?_⟩
  rw [asChannel_eval]
  intro M _ _
  simp

theorem prepend_delivers (ha : RoundAchieves a b r m ε) (hb : Delivers b c r k l δ) :
    Delivers a c r (k+1) (m+l) (ε+δ) := by
  obtain ⟨A,hA,he⟩ := ha
  obtain ⟨Z,G,_,_,_,_,_,D,y,hD,hd⟩ := hb
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    _,_,Circuit.prepend hA hD,?_⟩
  rw [serial_eval]
  exact close_add (close_channel (keep r m D) he) (keep_close r m D hd)

def DeliversTrace (a c : ν → ι → ℝ) (r k m : ℕ) (ε : ℝ) :=
  ∃ (Z G : Type) (_ : Fintype Z) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
    (_ : CompleteSpace G) (_ : FiniteDimensional ℂ G) (D : Channel Z (DataSpace ι ν) G) (y : G),
    Circuit r a c k m D y ∧
    TraceWithin (push D (rankOne ℂ (blockState a) (blockState a))) (rankOne ℂ y y) ε

theorem delivers_trace (ha : ∀ t, Valid univ (a t)) (hd : Delivers a c r k m ε) :
    DeliversTrace a c r k m ε := by
  obtain ⟨Z,G,_,_,_,_,_,D,y,hD,he⟩ := hd
  refine ⟨Z,G,_,_,_,_,_,D,y,hD,?_⟩
  have hx := block_unit a ha
  have hp := (isStarProjection_rankOne_self (𝕜:=ℂ) hx).nonneg
  have ht : trState (rankOne ℂ (blockState a) (blockState a)) 1 = 1 := by
    rw [trace_pure,vector_one,hx,one_pow]
  rw [← zero_add ε]
  refine trace_transfer D (circuit_unit hD) he ⟨hp,ht,hp,ht,?_,?_⟩
  · rw [sub_self]; exact IsSelfAdjoint.zero _
  exact (close_trace_iff _ rfl _).mp (fun _ _ _ => by simp)

end
end S7
