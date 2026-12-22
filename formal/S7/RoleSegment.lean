module

public import S7.RateSegment

/-! One role step on the supplied orbit. Each public message has
one physical sender. The proof uses all permutations with multiplicity. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
variable {b : ℕ} {a c : Fin (b+1) → ℝ} {i : Fin (b+1)}

def roleState (i : Fin (b+1)) (a c : Fin (b+1) → ℝ) (S : Finset (Fin (b+1)))
    (σ : Perm (Fin (b+1))) := if σ i ∈ S then permute c σ else permute a σ

def roleCredit (i s : Fin (b+1)) (a c : Fin (b+1) → ℝ) :=
  (∑ σ, inGroup i s σ)*pay i a c/(b:ℝ)

theorem perm_move (h : WeakMove i a c) (σ : Perm (Fin (b+1))) :
    WeakMove (σ i) (permute a σ) (permute c σ) := by
  refine ⟨perm_valid h.ha σ,by simpa [permute] using h.pos,by simpa [permute] using h.nn,
    by simpa [permute] using h.le,?_⟩
  exact fun j hj => h.fixed _ (fun he => hj (σ.symm_apply_eq.mp he))

theorem one_role (hb : 0 < b) (h : WeakMove i a c)
    (S : Finset (Fin (b+1))) (s : Fin (b+1)) (hs : s ∉ S) :
    RateAt (roleState i a c S) (roleState i a c (insert s S)) b 1 (roleCredit i s a c) := by
  obtain ⟨N,M,e,hl,hr⟩ := choose_part (fun σ : Perm (Fin (b+1)) => σ i = s)
  have : Nonempty (Fin N) := by
    obtain ⟨t,ht⟩ := e.surjective (Equiv.swap i s)
    cases t with
    | inl t => exact ⟨t⟩
    | inr t => exact (hr t (by simp [ht])).elim
  let u := roleState i a c S
  let v := roleState i a c (insert s S)
  have hu t : leftData e u t = permute a (e (.inl t)) := by simp [leftData,u,roleState,hl,hs]
  have hv t : leftData e v t = permute c (e (.inl t)) := by simp [leftData,v,roleState,hl]
  refine routed_one (restSites s) hb e ?_ ?_ ?_ ?_
  · intro σ
    unfold roleState
    split
    · exact perm_valid (weak_valid h) _
    exact perm_valid h.ha _
  · funext t; simp [rightData,roleState,hr]
  · intro t
    change WeakMove s (leftData e u t) (leftData e v t)
    rw [hu,hv]
    exact hl t ▸ perm_move h (e (.inl t))
  intro j hj
  let d := fun k => partyS univ a k-partyS univ c k
  have he : roleCredit i s a c = roleSum i s j d := by
    have ht := role_average i s j d hj
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ht
    rw [roleCredit,div_eq_iff (by positivity : (b:ℝ) ≠ 0),mul_comm (roleSum _ _ _ _),ht]
    simp only [inGroup,pay,d,sum_sub_distrib]
  rw [he,roleSum,← sum_chosen e _ (fun t => by simp [hr t])]
  refine le_of_eq (sum_congr rfl fun t _ => ?_)
  change (if e (.inl t) i = s then _ else _) =
    partyS univ (leftData e u t) j-partyS univ (leftData e v t) j
  rw [ite_eq_left (hl t),hu,hv,perm_entropy,perm_entropy]

theorem sender_role (hb : 0 < b) (h : WeakMove i a c)
    (S : Finset (Fin (b+1))) (s : Fin (b+1)) (hs : s ∉ S) :
    SegmentRate (roleState i a c S) (roleState i a c (insert s S)) b (roleCredit i s a c) :=
  forget_count (one_role hb h S s hs)

theorem counted_roles (hb : 0 < b) (h : WeakMove i a c) :
    RateAt (permute a) (permute c) b (b+1)
      ((Fintype.card (Perm (Fin (b+1))):ℝ)*pay i a c/b) := by
  have hh (S : Finset (Fin (b+1))) :
      RateAt (permute a) (roleState i a c S) b S.card (∑ s ∈ S, roleCredit i s a c) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty,show roleState i a c ∅ = permute a by funext σ; simp [roleState]]
      exact empty_at _ _
    | insert s S hs ih =>
      rw [card_insert_of_notMem hs,sum_insert hs,add_comm (roleCredit i s a c)]
      exact link_at ih (one_role hb h S s hs)
  have he : (∑ s, ∑ σ, inGroup i s σ) = (Fintype.card (Perm (Fin (b+1))):ℝ) := by
    rw [sum_comm]; simp [inGroup]
  have H := hh univ
  unfold roleCredit at H
  rw [show roleState i a c univ = permute c by funext σ; simp [roleState],
    ← sum_div,← sum_mul,he,card_univ,Fintype.card_fin] at H
  exact H

theorem all_roles (hb : 0 < b) (h : WeakMove i a c) :
    SegmentRate (permute a) (permute c) b
      ((Fintype.card (Perm (Fin (b+1))):ℝ)*pay i a c/b) :=
  forget_count (counted_roles hb h)

end
end S7
