module

public import S7.GroupRound
public import S7.Realization
public import S7.Routing

/-! In the k-th position of a sweep the sender depends on the copy.
A position is finished only after all its physical sender groups. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
variable {b : ℕ} {r x y : ℝ} {l T : ℕ}

def profile (x y : ℝ) (k : ℕ) (σ : Perm (Fin (b+1))) (j : Fin (b+1)) :=
  if (σ.symm j).val < k then y else x

theorem profile_mass (x y : ℝ) (k : ℕ) (hk : k ≤ b+1) (σ : Perm (Fin (b+1))) :
    ∑ j, profile x y k σ j = ((b:ℝ)+1)*x-k*(x-y) := by
  have he : profile x y k σ = permute (indexed (b+1) (level b k x (x-y))) σ := by
    funext j
    simp only [profile,permute,indexed,level,Nat.mod_eq_of_lt (σ.symm j).isLt,sub_sub_cancel]
  rw [he]
  unfold permute
  rw [Equiv.sum_comp]
  unfold indexed
  rw [Fin.sum_univ_eq_sum_range,level_mass hk]

theorem profile_valid (H : Mesh ((b:ℝ)+1) T l x y)
    (k : ℕ) (hk : k ≤ b+1) (σ : Perm (Fin (b+1))) :
    Valid univ (profile x y k σ) := by
  constructor
  · intro j _
    unfold profile; split
    · exact H.nn
    exact H.pos.le
  rw [profile_mass x y k hk]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr H.lt.le))).trans H.norm

theorem profile_move (H : Mesh ((b:ℝ)+1) T l x y)
    (k : Fin (b+1)) (σ : Perm (Fin (b+1))) :
    CellMove (σ k) (profile x y k.val σ) (profile x y (k.val+1) σ) x y := by
  have ha : profile x y k.val σ (σ k) = x := by simp [profile]
  have hb : profile x y (k.val+1) σ (σ k) = y := by simp [profile]
  refine ⟨⟨profile_valid H _ k.isLt.le _,H.pos.trans_eq ha.symm,H.nn.trans_eq hb.symm,
    by rw [ha,hb]; exact H.lt.le,?_⟩,ha,hb,?_⟩
  · intro j hj
    have h : (σ.symm j).val ≠ k.val := fun he => hj (σ.symm_apply_eq.mp (Fin.ext he))
    simp only [profile,show (σ.symm j).val < k.val+1 ↔ (σ.symm j).val < k.val by omega]
  intro j; unfold profile; split <;> simp

theorem profile_credit (x y : ℝ) (k : Fin (b+1)) (σ : Perm (Fin (b+1)))
    (j : Fin (b+1)) (hj : j ≠ σ k) :
    partyS univ (profile x y k.val σ) j - partyS univ (profile x y (k.val+1) σ) j =
      flagLoss x y σ k (σ k) j := by
  have h : (σ.symm j).val ≠ k.val := fun he => hj (σ.symm_apply_eq.mp (Fin.ext he))
  rw [partyS,partyS,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
    profile_mass _ _ _ k.isLt.le,profile_mass _ _ _ k.isLt,flagLoss,ite_eq_left rfl]
  simp only [profile,Nat.cast_succ,
    show (σ.symm j).val < k.val+1 ↔ (σ.symm j).val < k.val by omega,Fin.lt_def,early,late,others]
  split <;> ring_nf

def inPosition (x y : ℝ) (k : Fin (b+1)) (s : ℕ) (σ : Perm (Fin (b+1))) :=
  if (σ k).val < s then profile x y (k.val+1) σ else profile x y k.val σ

theorem inPosition_valid (H : Mesh ((b:ℝ)+1) T l x y)
    (k : Fin (b+1)) (s : ℕ) (σ : Perm (Fin (b+1))) :
    Valid univ (inPosition x y k s σ) := by
  unfold inPosition
  split
  · exact profile_valid H _ k.isLt σ
  exact profile_valid H _ k.isLt.le σ

end
end S7
