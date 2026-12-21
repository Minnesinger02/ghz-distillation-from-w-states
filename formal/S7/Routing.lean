module

public import S7.Circuit

/-! A segment is specified by the circuits it can precede. Composition
retains all old labels, even across a change of partition. -/
@[expose] public section
namespace S7
open Finset
noncomputable section
set_option synthInstance.maxSize 512
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {a b c : ν → ι → ℝ} {r k m k' m' : ℕ} {ε δ : ℝ}

def Segment (a b : ν → ι → ℝ) (r k m : ℕ) (ε : ℝ) :=
  ∀ ⦃c : ν → ι → ℝ⦄ ⦃k' m' : ℕ⦄ ⦃δ : ℝ⦄, Delivers b c r k' m' δ →
    Delivers a c r (k+k') (m+m') (ε+δ)

theorem empty_segment (a : ν → ι → ℝ) (r : ℕ) : Segment a a r 0 0 0 := by
  intro c k m δ h
  simpa using h

theorem link (h : Segment a b r k m ε) (g : Segment b c r k' m' δ) :
    Segment a c r (k+k') (m+m') (ε+δ) := by
  intro d i j η hd
  simpa only [add_assoc] using h (g hd)

theorem segment_trace (h : Segment a b r k m ε) (ha : ∀ t, Valid univ (a t))
    (hb : ∀ t, Valid univ (b t)) (he : ε ≤ δ) : DeliversTrace a b r k m δ := by
  have hd := h (finish_delivers r b hb)
  simp only [add_zero] at hd
  obtain ⟨Z,G,z,g,j,u,v,D,y,hD,hh⟩ := hd
  apply delivers_trace ha
  exact ⟨Z,G,z,g,j,u,v,D,y,hD,fun M hp hu => (hh M hp hu).trans he⟩

theorem route {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (e : (U ⊕ V) ≃ ν) (hb : ∀ t, Valid univ (b t)) (he : rightData e a = rightData e b)
    (h : RoundAchieves (leftData e a) (leftData e b) r m ε) : Segment a b r 1 m ε := by
  intro c k l δ hd
  obtain ⟨A,hA,hh⟩ := h
  obtain ⟨Z,G,_,_,_,_,_,D,y,hD,hc⟩ := hd
  rw [add_comm 1]
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    _,_,Circuit.selected e he hA hD,?_⟩
  rw [serial_eval]
  exact close_add (close_channel (keep r m D) (subset_round e hb he A hh)) (keep_close r m D hc)

theorem forward_segments (v : ℕ → ν → ι → ℝ) (m : ℕ → ℕ) (n d : ℕ) (ε : ℝ)
    (h : ∀ t ∈ range n, Segment (v t) (v (t+1)) r d (m t) ε) :
    Segment (v 0) (v n) r (n*d) (∑ t ∈ range n, m t) (n*ε) := by
  induction n with
  | zero => simpa using empty_segment (v 0) r
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact link (ih fun t ht => h t (mem_range.mpr (by have := mem_range.mp ht; omega)))
      (h n (by simp))

theorem reverse_segments (v : ℕ → ν → ι → ℝ) (m : ℕ → ℕ) (n d : ℕ) (ε : ℝ)
    (h : ∀ t ∈ range n, Segment (v (t+1)) (v t) r d (m t) ε) :
    Segment (v n) (v 0) r (n*d) (∑ t ∈ range n, m t) (n*ε) := by
  induction n with
  | zero => simpa using empty_segment (v 0) r
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,Nat.cast_succ,add_mul,one_mul,add_comm (n*d),
      add_comm (∑ t ∈ range n, m t),add_comm ((n:ℝ)*ε)]
    exact link (h n (by simp))
      (ih fun t ht => h t (mem_range.mpr (by have := mem_range.mp ht; omega)))

end
end S7
