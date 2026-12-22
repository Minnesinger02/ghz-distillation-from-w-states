module

public import S7.Pooling

/-! Pooling and time composition commute with repetition of a fixed
input list. The error and public-message count are explicit witnesses. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section

variable {ι U V ν : Type} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype ν] [DecidableEq ν]
    {a b c : ν → ι → ℝ} {i : ι} {r : ℕ} {g h : ℝ}

def SegmentRate (a b : ν → ι → ℝ) (r : ℕ) (g : ℝ) :=
  ∀ y < g, ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N*y ≤ (m:ℝ)*log 2 ∧
      Segment (repeatList a N) (repeatList b N) r k m (e N)

def RateAt (a b : ν → ι → ℝ) (r k : ℕ) (g : ℝ) :=
  ∀ y < g, ∃ (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N*y ≤ (m:ℝ)*log 2 ∧
      Segment (repeatList a N) (repeatList b N) r k m (e N)

theorem empty_at (a : ν → ι → ℝ) (r : ℕ) : RateAt a a r 0 0 := by
  intro y hy
  refine ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun N =>
    ⟨0,?_,empty_segment _ _⟩⟩
  rw [Nat.cast_zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hy.le

theorem link_at {k l : ℕ} (ha : RateAt a b r k g) (hb : RateAt b c r l h) :
    RateAt a c r (k+l) (g+h) := by
  intro y hy
  let d := (g+h-y)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨e,he,h₁⟩ := ha _ (sub_lt_self g hd)
  obtain ⟨f,hf,h₂⟩ := hb _ (sub_lt_self h hd)
  refine ⟨fun N => e N+f N,by simpa using he.add hf,?_⟩
  filter_upwards [h₁,h₂] with N h₁ h₂
  obtain ⟨m,hm,hs⟩ := h₁
  obtain ⟨n,hn,ht⟩ := h₂
  refine ⟨_,?_,link hs ht⟩
  rw [Nat.cast_add,add_mul,show y = (g-d)+(h-d) by unfold d; ring,mul_add]
  exact add_le_add hm hn

theorem forget_count {k : ℕ} (h : RateAt a b r k g) : SegmentRate a b r g := by
  intro y hy
  exact ⟨k,h y hy⟩

theorem zero_rate (a : ν → ι → ℝ) (r : ℕ) : SegmentRate a a r 0 := by
  intro y hy
  refine ⟨0,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun N =>
    ⟨0,?_,empty_segment _ _⟩⟩
  rw [Nat.cast_zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hy.le

theorem rate_link (ha : SegmentRate a b r g) (hb : SegmentRate b c r h) :
    SegmentRate a c r (g+h) := by
  intro y hy
  let d := (g+h-y)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨k,e,he,h₁⟩ := ha _ (sub_lt_self g hd)
  obtain ⟨l,f,hf,h₂⟩ := hb _ (sub_lt_self h hd)
  refine ⟨k+l,fun N => e N+f N,by simpa using he.add hf,?_⟩
  filter_upwards [h₁,h₂] with N h₁ h₂
  obtain ⟨m,hm,hs⟩ := h₁
  obtain ⟨n,hn,ht⟩ := h₂
  refine ⟨_,?_,link hs ht⟩
  rw [Nat.cast_add,add_mul,show y = (g-d)+(h-d) by unfold d; ring,mul_add]
  exact add_le_add hm hn

def repeatSplit (e : (U ⊕ V) ≃ ν) (N : ℕ) :
    (U × Fin N ⊕ V × Fin N) ≃ (ν × Fin N) :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (Equiv.refl _))

theorem routed_one [Nonempty U] (R : Receivers i r) (hr : 0 < r)
    (e : (U ⊕ V) ≃ ν) (hv : ∀ t, Valid univ (b t)) (he : rightData e a = rightData e b)
    (hw : ∀ u, WeakMove i (leftData e a u) (leftData e b u))
    (hg : ∀ j, j ≠ i → g ≤ ∑ u, (partyS univ (leftData e a u) j-partyS univ (leftData e b u) j)) :
    RateAt a b r 1 g := by
  intro y hy
  obtain ⟨f,hf,hs⟩ := pooled_round R hr hw hy hg
  refine ⟨f,hf,?_⟩
  filter_upwards [hs] with N hN
  obtain ⟨m,hm,h⟩ := hN
  have hr' : rightData (repeatSplit e N) (repeatList a N) =
      rightData (repeatSplit e N) (repeatList b N) := by
    funext t; exact congrFun he t.1
  exact ⟨m,hm,route (repeatSplit e N) (fun t => hv t.1) hr' h⟩

theorem routed_rate [Nonempty U] (R : Receivers i r) (hr : 0 < r)
    (e : (U ⊕ V) ≃ ν) (hv : ∀ t, Valid univ (b t)) (he : rightData e a = rightData e b)
    (hw : ∀ u, WeakMove i (leftData e a u) (leftData e b u))
    (hg : ∀ j, j ≠ i → g ≤ ∑ u, (partyS univ (leftData e a u) j-partyS univ (leftData e b u) j)) :
    SegmentRate a b r g :=
  forget_count (routed_one R hr e hv he hw hg)

end
end S7
