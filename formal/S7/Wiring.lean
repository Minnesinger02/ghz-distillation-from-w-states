module

public import S7.Readout

/-! A finite circuit with its local output wires. Placement of the bits
is tied to the same receiver assignment as the decoder in that round.
The syntax has no correctness, rate or fidelity premise. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {i : ι} {k r m l t : ℕ}

/-- The public outcome is the bin, or the individual tail word. On the
tail the bin channel writes a fixed label at each site. -/
def Placed (R : Receivers i r) (A : RoundMap ι ν r m) : Prop :=
  ∃ (a c : ν → ι → ℝ) (h : ∀ t, WeakMove i (a t) (c t))
    (F : Fin r → ν → QFlags) (hf : ∀ j t, MatchesMove i (R.sites j) (a t) (c t) (F j t))
    (B : Broadcast (ν → Bit) (DataSpace ι ν) r (2^m)),
    UsesBins (wInput R h F hf) (localControls R a c) B ∧ A = afterEmbedding (senderMap h) B

theorem round_placed {a c : ν → ι → ℝ} {A : RoundMap ι ν r m} (h : LocalRound a c r m A) :
    ∃ i : ι, ∃ R : Receivers i r, Placed R A := by
  cases h with
  | make R h F hf B hb => exact ⟨_,R,a,c,h,F,hf,B,hb,rfl⟩

inductive Wired (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (r : ℕ) : ℕ → ∀ m : ℕ,
    ∀ {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G], Channel Z (DataSpace ι ν) G →
      Readout ι ν m G → Prop where
  | empty : Wired ι ν r 0 0 (asChannel (LinearIsometryEquiv.refl ℂ
      (DataSpace ι ν)).toLinearIsometry) (bareReadout ι ν)
  | whole {i : ι} {R : Receivers i r} {k m l : ℕ}
      {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G}
      {S : Readout ι ν l G} {A : RoundMap ι ν r m} (hp : Placed R A) (hd : Wired ι ν r k l D S) :
      Wired ι ν r (k+1) (m+l) (serial A (keep r m D)) (nextReadout R m S)
  | subset {i : ι} {R : Receivers i r} {U V : Type}
      [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (e : (U ⊕ V) ≃ ν) {k m l : ℕ}
      {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
      [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G}
      {S : Readout ι ν l G} {A : RoundMap ι U r m} (hp : Placed R A) (hd : Wired ι ν r k l D S) :
      Wired ι ν r (k+1) (m+l) (serial (someRound e A) (keep r m D)) (nextReadout R m S)

variable {Z G : Type} [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] [FiniteDimensional ℂ G] {D : Channel Z (DataSpace ι ν) G}
    {y : G} {a c : ν → ι → ℝ} {ε : ℝ}

theorem wire_circuit [Nonempty ι] (h : Circuit r a c k m D y) :
    ∃ S : Readout ι ν m G, Wired ι ν r k m D S ∧ ShowsTarget S y (blockState c) ∧
      ‖blockState c‖ = 1 := by
  induction h with
  | finish a ha => exact ⟨_, .empty, bare_shows _, block_unit _ ha⟩
  | prepend h _ ih =>
    obtain ⟨i,R,hp⟩ := round_placed h
    obtain ⟨S,hS,he,hn⟩ := ih
    exact ⟨_,.whole hp hS,next_shows R _ he,hn⟩
  | selected e _ h _ ih =>
    obtain ⟨i,R,hp⟩ := round_placed h
    obtain ⟨S,hS,he,hn⟩ := ih
    exact ⟨_,.subset e hp hS,next_shows R _ he,hn⟩


/-- A concrete, finite, trace-preserving channel on the entire input
space, with only local relabeling and disposal after the last broadcast. -/
def Runs (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (r k t : ℕ) (x : DataSpace ι ν) (ρ : OutSpace ι (2^t) →L[ℂ] OutSpace ι (2^t)) :=
  ∃ (m l : ℕ) (h : t+l=m) (Z G : Type) (_ : Fintype Z)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (_ : FiniteDimensional ℂ G) (D : Channel Z (DataSpace ι ν) G) (S : Readout ι ν m G),
    Wired ι ν r k m D S ∧
    push (serial D (readChannel S h)) (rankOne ℂ x x) = ρ

def Produces (x : DataSpace ι ν) (r k t : ℕ) (ε : ℝ) :=
  ∃ ρ, Runs ι ν r k t x ρ ∧ TraceWithin ρ (rankOne ℂ (target ι (2^t)) (target ι (2^t))) ε

theorem read_trace [Nonempty ι] {S : Readout ι ν m G} (h : t+l=m)
    {v : DataSpace ι ν} (hs : ShowsTarget S y v) (hv : ‖v‖ = 1)
    {x : DataSpace ι ν} (ha : TraceWithin (push D (rankOne ℂ x x)) (rankOne ℂ y y) ε) :
    TraceWithin (push (serial D (readChannel S h)) (rankOne ℂ x x))
      (rankOne ℂ (target ι (2^t)) (target ι (2^t))) ε := by
  have hi := read_ideal h hs hv
  have hh := trace_transfer (readChannel S h) (target_unit (ι:=ι) (d:=2^t) (by positivity))
    (x:=y) (ε:=0) (by rw [hi]; exact fun _ _ _ => by simp) ha
  rw [add_zero] at hh
  have hp : push (serial D (readChannel S h)) (rankOne ℂ x x) =
      push (readChannel S h) (push D (rankOne ℂ x x)) := by
    rw [push,Fintype.sum_prod_type,sum_comm,push,push]
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,serial,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,map_sum]
  rwa [hp]

theorem exact_output [Nonempty ι] (hd : DeliversTrace a c r k m ε) (ht : t ≤ m) :
    Produces (blockState a) r k t ε := by
  obtain ⟨Z,G,_,_,_,_,_,D,y,hD,he⟩ := hd
  obtain ⟨S,hS,hs,hv⟩ := wire_circuit hD
  have h := Nat.add_sub_of_le ht
  exact ⟨_,⟨m,m-t,h,Z,G,_,_,_,_,_,D,S,hS,rfl⟩,read_trace h hs hv he⟩

end
end S7
