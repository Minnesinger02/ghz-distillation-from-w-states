module

public import S7.LetterRecovery

/-! A fixed finite alphabet of letter types. The order and frequencies can
change arbitrarily, without a convergence hypothesis on the composition. -/
@[expose] public section
namespace S7
open Finset Filter Topology Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L]
    {i : ι} {r : ℕ} [NeZero r] {R : Receivers i r} (A : L → Letter R)
    (t : ∀ N : ℕ, Fin N → L)

def leastCredit (N : ℕ) : ℝ :=
  univ.inf' (univ_nonempty (α:=Fin r)) fun j =>
    (∑ u : Fin N, (A (t N u)).info j) / N

theorem credit_bounded_below : IsBoundedUnder (· ≥ ·) atTop (leastCredit A t) := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p : L × Fin r => (A p.1).info p.2)).bddBelow
  refine isBoundedUnder_of_eventually_ge (a:=b) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  unfold leastCredit
  refine le_inf' _ _ fun j _ => (le_div_iff₀ (by positivity : (0:ℝ) < N)).mpr ?_
  have hh (u : Fin N) (_ : u ∈ univ) : b ≤ (A (t N u)).info j :=
    hb ⟨(t N u,j),rfl⟩
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm b] using sum_le_sum hh

theorem recovery_liminf {y : ℝ} (hy : 0 ≤ y) (hl : y < liminf (leastCredit A t) atTop) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, JointRecovery (fun u => A (t N u)) (2^⌊(N:ℝ)*y⌋₊) (e N) := by
  obtain ⟨c,hyc,hc⟩ := exists_between hl
  obtain ⟨V,hV⟩ := (Set.finite_range (fun p : L × Fin r =>
    moment ((A p.1).spectrum p.2) (chiNat ((A p.1).spectrum p.2)))).bddAbove
  obtain ⟨e,he,h⟩ := step_guarantee r V hy (Or.inr hyc)
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_lt_of_lt_liminf hc (credit_bounded_below A t)]
    with N hN hcredit
  let : NeZero N := ⟨hN.ne'⟩
  refine recovery_of_credit (c:=c) (V:=V) _ (by positivity) ?_ ?_ ?_
  · rw [Fintype.card_fin]
    exact h N hN
  · intro j
    have hj : c ≤ (∑ u : Fin N, (A (t N u)).info j) / N :=
      hcredit.le.trans (inf'_le _ (mem_univ j))
    rw [Fintype.card_fin,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < N)).mp hj
  exact fun j u => hV ⟨(t N u,j),rfl⟩

end
end S7
