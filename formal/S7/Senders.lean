module

public import S7.SweepStates

/-! A partition of the actual copies for each sender. The zero terms in
flagLoss are exactly the complement of this partition. -/
@[expose] public section
namespace S7
open Equiv Finset Real
noncomputable section

variable {ν : Type} [Fintype ν] [DecidableEq ν] {b : ℕ}
    {x y p n : ℝ} {T l : ℕ}

omit [DecidableEq ν] in
theorem choose_part (P : ν → Prop) [DecidablePred P] :
    ∃ (N M : ℕ) (e : (Fin N ⊕ Fin M) ≃ ν),
      (∀ t, P (e (.inl t))) ∧ ∀ s, ¬P (e (.inr s)) := by
  let f := (Fintype.equivFin {z // P z}).symm
  let g := (Fintype.equivFin {z // ¬P z}).symm
  exact ⟨_,_,(f.sumCongr g).trans (Equiv.sumCompl P),fun t => (f t).property,
    fun s => (g s).property⟩

omit [DecidableEq ν] in
theorem sum_chosen {U V : Type} [Fintype U] [Fintype V] (e : (U ⊕ V) ≃ ν)
    (f : ν → ℝ) (hf : ∀ j, f (e (.inr j)) = 0) : ∑ j, f (e (.inl j)) = ∑ t, f t := by
  rw [← e.sum_comp f,Fintype.sum_sum_type,sum_eq_zero (s:=univ) (fun j _ => hf j),add_zero]

theorem one_sender (hb : 2 ≤ b) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (H : Mesh ((b:ℝ)+1) T l x y) (ht : 0 < T)
    (σ : ν → Perm (Fin (b+1))) (k i : Fin (b+1))
    (hu : ∑ t, inGroup k i (σ t) ≤ n/((b:ℝ)+1)) :
    ∃ (m : ℕ) (j : Fin (b+1)), j ≠ i ∧
      Segment (fun t => inPosition x y k i.val (σ t))
        (fun t => inPosition x y k (i.val+1) (σ t)) b 1 m (groupError p n b) ∧
      (∑ t, flagLoss x y (σ t) k i j) - (m:ℝ)*log 2 ≤
        1024*p*groupCharge n ((b:ℝ)+1) T l := by
  obtain ⟨N,M,e,hu',hv'⟩ := choose_part (fun t => σ t k = i)
  have hN : (N:ℝ) ≤ n/((b:ℝ)+1) := by
    rw [← sum_chosen e _ (fun s => by simp [inGroup,hv' s])] at hu
    simpa only [inGroup,hu',ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      using hu
  let a := fun t => inPosition x y k i.val (σ t)
  let c := fun t => inPosition x y k (i.val+1) (σ t)
  have ha (t : Fin N) : leftData e a t = profile x y k.val (σ (e (.inl t))) := by
    simp [a,leftData,inPosition,hu']
  have hc (t : Fin N) : leftData e c t = profile x y (k.val+1) (σ (e (.inl t))) := by
    simp [c,leftData,inPosition,hu']
  have hm t : CellMove i (leftData e a t) (leftData e c t) x y := by
    rw [ha,hc]
    exact (hu' t) ▸ profile_move H k (σ (e (.inl t)))
  obtain ⟨m,j,hj,hg,hcost⟩ := finite_group (restSites i) (by omega) H hn hp ht hN hm
  have he : rightData e a = rightData e c := by
    funext t
    have hs : (σ (e (.inr t)) k).val ≠ i.val := fun hh => hv' t (Fin.ext hh)
    unfold rightData a c inPosition
    simp only [show (σ (e (.inr t)) k).val < i.val+1 ↔ (σ (e (.inr t)) k).val < i.val by omega]
  refine ⟨m,j,hj,route e (fun _ => inPosition_valid H _ _ _) he hg,?_⟩
  rw [← sum_chosen e _ (fun s => by simp [flagLoss,hv' s])]
  refine le_trans (le_of_eq (congrArg (· - (m:ℝ)*log 2) (sum_congr rfl fun t _ => ?_))) hcost
  rw [ha,hc,profile_credit _ _ _ _ _ (by rwa [hu']),hu']

end
end S7
