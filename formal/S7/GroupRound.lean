module

public import S7.Threshold

/-! A joint code on one actual group of weak measurements. The inputs
may have different receiver spectra, and the group may be empty. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def groupError (p n : ℝ) (b : ℕ) := √(20*b*exp (-(p*log n)))

theorem finite_group {ι : Type} [Fintype ι] [DecidableEq ι] {i : ι}
    {b T l N : ℕ} (R : Receivers i b) (hb : 0 < b)
    {r p n x y : ℝ} (H : Mesh r T l x y) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (ht : 0 < T) (hN : (N:ℝ) ≤ n/r)
    {a c : Fin N → ι → ℝ} (h : ∀ t, CellMove i (a t) (c t) x y) :
    ∃ (m : ℕ) (j : ι), j ≠ i ∧ RoundAchieves a c b m (groupError p n b) ∧
      (∑ t, (partyS univ (a t) j-partyS univ (c t) j)) - (m:ℝ)*log 2 ≤
        1024*p*groupCharge n r T l := by
  obtain ⟨ha,hab,ht',h2,h1,hf⟩ := threshold_bounds H hn hp ht hN
  let W := fun t => (h t).toWeakMove
  choose F hF using fun j t => weak_flags (W t) (R.other j)
  let I := wInput R W F hF
  let s := fun j t => chiNat (F j t)
  let S := fun j => ∑ t, s j t
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  obtain ⟨j,_,hj⟩ := exists_min_image univ S univ_nonempty
  have hu : S j ≤ N*log 2 := by
    have hh t : s j t ≤ log 2 := by
      rw [show s j t = _ from (hF j t).credit]
      exact (sub_le_self _ (entropy_range (weak_valid (W t)) (mem_univ _)).1).trans
        (entropy_range (W t).ha (mem_univ _)).2
    exact (sum_le_sum (s:=univ) fun t _ => hh t).trans_eq (by simp)
  have hv (j : Fin b) : 4*(p*log n) * sumVar (fun t => atomWeight (F j t))
      (fun t z => s j t-logRatio (F j t) z) ≤ threshold p n r T l ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [ha])) h1
    exact (sum_le_sum (s:=univ) fun t _ =>
      cell_variance H (h t) (R.other j) (hF j t)).trans_eq (by simp)
  obtain ⟨hcost,hcode⟩ := group_code I
    (fun j t => atomP (F j t)) (fun j t => atomQ (F j t)) (fun j t => atomWeight (F j t))
    (fun j => tensor_law (F j) rfl) s ht' ha hab (by simp [Bit]) hu (fun k => hj k (mem_univ _))
    (fun _ _ => atom_nn _) (fun _ _ => atom_total _) (fun _ _ => atom_mean _)
    (fun k t => cell_center H (h t) (R.other k) (hF k t)) hv h2
  refine ⟨_,R.sites j,R.other j,execute_code R W F hF hcode,?_⟩
  have he : (∑ t, (partyS univ (a t) (R.sites j)-partyS univ (c t) (R.sites j))) = S j :=
    sum_congr rfl fun t _ => (hF j t).credit.symm
  rw [he]
  have hs := mul_le_mul_of_nonneg_right hcost log_two_pos.le
  rw [sub_mul,add_mul 1,one_mul,div_mul_cancel₀ _ log_two_pos.ne',
    div_mul_cancel₀ _ log_two_pos.ne'] at hs
  exact hs.trans hf

end
end S7
