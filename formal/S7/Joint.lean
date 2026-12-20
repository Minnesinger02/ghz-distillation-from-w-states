module

public import S7.Flags
public import S7.Coherence

/-! Coherent decoding without assuming a joint eigenbasis. Products are
formed in a fixed order. Completion gives an isometry on every input.
The overlap estimate uses commutation only between different receivers. -/
@[expose] public section
namespace S7
open Finset CFC
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {K : Type} [Fintype K] {n : ℕ}

def seqOp : (n : ℕ) → (Fin n → A) → A
  | 0, _ => 1
  | n+1, X => X 0 * seqOp n (fun j => X j.succ)

omit [PartialOrder A] [StarOrderedRing A] in
theorem seq_comm (x : A) (Y : Fin n → A) (h : ∀ j, Commute x (Y j)) :
    Commute x (seqOp n Y) := by
  induction n with
  | zero => rw [seqOp]; exact Commute.one_right _
  | succ n ih =>
    rw [seqOp]
    exact (h 0).mul_right (ih _ fun j => h j.succ)

theorem seq_union (X : Fin n → A) (h0 : ∀ j, 0 ≤ X j) (h1 : ∀ j, X j ≤ 1)
    (hc : ∀ i j, i ≠ j → Commute (X i) (X j)) :
    0 ≤ seqOp n X ∧ seqOp n X ≤ 1 ∧ 1-seqOp n X ≤ ∑ j, (1-X j) := by
  induction n with
  | zero => simp [seqOp]
  | succ n ih =>
    let Y := fun j : Fin n => X j.succ
    let B := seqOp n Y
    have h := ih Y (fun j => h0 _) (fun j => h1 _)
      (fun i j hij => hc _ _ (by simpa using hij))
    have he : Commute (X 0) B := seq_comm _ _ (fun j => hc _ _ (Fin.succ_ne_zero j).symm)
    have ht := Commute.mul_nonneg (h0 0) (sub_nonneg.mpr h.2.1)
      ((Commute.one_right _).sub_right he)
    have ht' := Commute.mul_nonneg (sub_nonneg.mpr (h1 0)) (sub_nonneg.mpr h.2.1)
      ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right he))
    rw [seqOp,Fin.sum_univ_succ]
    refine ⟨Commute.mul_nonneg (h0 0) h.1 he,?_,?_⟩
    · rw [mul_sub,mul_one,sub_nonneg] at ht
      exact ht.trans (h1 0)
    refine le_trans ?_ (add_le_add (le_refl _) h.2.2)
    rw [← sub_nonneg]
    convert ht' using 1
    noncomm_ring

omit [PartialOrder A] [StarOrderedRing A] in
theorem coherent_isometry (L : Fin n → K → A) (hn : ∀ i, ∑ k, star (L i k)*L i k = 1) :
    ∑ r : Fin n → K, star (seqOp n (fun i => L i (r i))) *
        seqOp n (fun i => L i (r i)) = 1 := by
  induction n with
  | zero => simp [seqOp]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => K)).sum_comp,Fintype.sum_prod_type,sum_comm]
    refine Eq.trans (sum_congr rfl ?_) (ih (fun j => L j.succ) (fun j => hn _))
    intro r _
    change (∑ k, star (seqOp (n+1) (fun i => L i (Fin.cons (α:=fun _ => K) k r i))) *
      seqOp (n+1) (fun i => L i (Fin.cons (α:=fun _ => K) k r i))) = _
    simp only [seqOp,Fin.cons_zero,Fin.cons_succ,star_mul]
    simp_rw [mul_assoc,← mul_assoc (star (L 0 _)),← mul_sum,← sum_mul,hn,one_mul]

theorem joint_union (Q : Fin n → A) (h0 : ∀ j, 0 ≤ Q j) (h1 : ∀ j, Q j ≤ 1)
    (hc : ∀ i j, i ≠ j → Commute (sqrt (Q i)) (sqrt (Q j))) :
    1-seqOp n (fun j => sqrt (Q j)) ≤ ∑ j, (1-Q j) := by
  have h := seq_union _ (fun j => sqrt_nonneg (Q j))
    (fun j => (sqrt_le_sqrt _ _ (h1 j)).trans_eq (sqrt_one (A:=A))) hc
  exact h.2.2.trans (sum_le_sum fun j _ => sub_le_sub_left
    (CStarAlgebra.self_le_sqrt_of_nonneg_of_norm_le_one (h0 j)
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (h0 j)).mpr (h1 j))) _)

end
end S7
