module

public import S7.Mesh
public import S7.StepRate

/-! Real flags on a grid step. A positive coordinate is at least x/4,
so a nonzero marginal determinant is at least x²/16. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i j : ι}
  {x y r : ℝ} {T l : ℕ}

structure CellMove (i : ι) (a c : ι → ℝ) (x y : ℝ) : Prop extends WeakMove i a c where
  start : a i = x
  finish : c i = y
  levels : ∀ j, a j = x ∨ a j = y

theorem det_interval (ha : Valid univ a) (j : ι) : determinantAt j a ∈ Set.Icc (0:ℝ) (1/4) := by
  have hs : 0 ≤ ∑ k ∈ univ.erase j, a k := sum_nonneg fun k _ => ha.nn k (mem_univ _)
  have hu : a j + (∑ k ∈ univ.erase j, a k) ≤ 1 := by
    rw [add_sum_erase _ _ (mem_univ j)]; exact ha.norm
  exact ⟨mul_nonneg (ha.nn _ (mem_univ j)) hs,det_feasible (ha.nn _ (mem_univ j)) hs hu⟩

theorem mesh_det (H : Mesh r T l x y) (ha : Valid univ a)
    (hl : ∀ j, a j = x ∨ a j = y) (j : ι) :
    determinantAt j a = 0 ∨ x^2/16 ≤ determinantAt j a := by
  have hs (k) (hk : a k ≠ 0) : x/4 ≤ a k := by
    rcases hl k with he|he
    · linarith [H.pos]
    rcases H.small with h|h
    · exact (hk (he.trans h)).elim
    exact h.trans_eq he.symm
  by_cases h : a j = 0
  · left; simp [determinantAt,h]
  by_cases he : ∀ k ∈ univ.erase j, a k = 0
  · left; rw [determinantAt,sum_eq_zero he,mul_zero]
  push Not at he
  obtain ⟨k,hk,hn⟩ := he
  have hb := (hs k hn).trans (single_le_sum (f:=a)
    (fun t _ => ha.nn t (mem_univ t)) hk)
  right
  rw [determinantAt,show x^2/16 = (x/4)*(x/4) by ring]
  have hx := H.pos
  exact mul_le_mul (hs j h) hb (by positivity) (ha.nn _ (mem_univ _))

theorem final_levels (h : CellMove i a c x y) (j : ι) : c j = x ∨ c j = y := by
  by_cases he : j = i
  · exact Or.inr (he ▸ h.finish)
  rw [h.fixed j he]
  exact h.levels j

theorem cell_gap (h : CellMove i a c x y) (hj : j ≠ i) :
    determinantAt j a - determinantAt j c = a j*(x-y) := by
  rw [determinantAt,determinantAt,sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
    weak_total h.toWeakMove,h.fixed j hj,h.start,h.finish]
  ring

theorem cell_credit (H : Mesh r T l x y) (h : CellMove i a c x y) (hj : j ≠ i) :
    let g := partyS univ a j - partyS univ c j
    0 ≤ g ∧ g ≤ 12*x*(x-y)*meshLog r T l ∧ g ≤ 168*log r/(r^2*T) := by
  have hx := H.pos
  have hx' : x ≤ 1 := by nlinarith [H.norm,H.hr]
  have ha := det_interval h.ha j
  have hb := det_interval (weak_valid h.toWeakMove) j
  have hl := mesh_det H h.ha h.levels j
  have hu : a j ≤ x := by rcases h.levels j with he|he <;> linarith [H.lt]
  have hm : determinantAt j c ≤ determinantAt j a :=
    sub_nonneg.mp ((cell_gap h hj).symm ▸ mul_nonneg (h.ha.nn j (mem_univ _))
      (sub_nonneg.mpr H.lt.le))
  have hd : determinantAt j a - determinantAt j c ≤ x*(x-y) := by
    rw [cell_gap h hj]
    exact mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr H.lt.le)
  have ht := flag_mean hx hx' hb.1 hm ha.2 hl hd
  rw [H.scale] at ht
  dsimp only [partyS]
  rw [← sub_mul]
  refine ⟨mul_nonneg (sub_nonneg.mpr (f_mono hb ha hm)) log_two_pos.le,ht,ht.trans ?_⟩
  exact (show 12*x*(x-y)*meshLog r T l = 12*(x*(x-y)*meshLog r T l) by ring).le.trans
    ((mul_le_mul_of_nonneg_left H.first (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by ring))

end
end S7
