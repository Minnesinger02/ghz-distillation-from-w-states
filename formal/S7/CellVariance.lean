module

public import S7.CellLoss

/-! Section 5 estimates for actual flag spectra. Null atoms are assigned
Lean's total log value and have zero probability. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {x y r : ℝ} {T l : ℕ}

theorem mesh_eigen (H : Mesh r T l x y) {p d : ℝ} (he : p*(1-p) = d)
    (hd : d = 0 ∨ x^2/16 ≤ d) :
    -(6*meshLog r T l) ≤ log p ∧ log p ≤ 0 := by
  rcases hd with hd|hd
  · rw [hd] at he
    rcases mul_eq_zero.mp he with h|h
    · rw [h,log_zero]; constructor <;> linarith [H.one]
    rw [sub_eq_zero.mp h |>.symm,log_one]
    constructor <;> linarith [H.one]
  have hx := H.pos
  have hu : x ≤ 1 := by nlinarith [H.hr,H.norm]
  have h1 : x^2/16 ≤ p := by nlinarith [sq_nonneg p]
  have h2 : 0 < p := lt_of_lt_of_le (by positivity) h1
  have h3 : p ≤ 1 := by nlinarith [sq_nonneg (1-p),sq_nonneg x]
  exact ⟨by linarith [flag_log hx hu h1,H.scale],log_nonpos h2.le h3⟩

abbrev QAtom := AtomSpace Bit 2 2

def logRatio (F : QFlags) (z : QAtom) := log (atomP F z) - log (atomQ F z)

theorem atom_nn (F : QFlags) (z : QAtom) : 0 ≤ atomWeight F z :=
  div_nonneg (joint_mass_nn F _ _ _) (by positivity)

theorem atom_exponential (F : QFlags) (ho : ∀ w, Orthonormal ℂ (F.u w)) :
    ∑ z, atomWeight F z * exp (-logRatio F z) ≤ 1 := by
  simpa only [atomWeight,atomP,atomQ,Fintype.sum_prod_type,div_mul_eq_mul_div,← sum_div,
    logRatio,avg] using information_exp F ho

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i j : ι} {F : QFlags}

theorem cell_ratio (H : Mesh r T l x y) (h : CellMove i a c x y) (hf : MatchesMove i j a c F)
    (z : QAtom) : |logRatio F z| ≤ 6*meshLog r T l := by
  have hp := mesh_eigen H (hf.after z.1 z.2.1)
    (mesh_det H (weak_valid h.toWeakMove) (final_levels h) j)
  have hq := mesh_eigen H (hf.before z.2.2) (mesh_det H h.ha h.levels j)
  rw [logRatio,atomP,atomQ,abs_le]
  constructor <;> linarith

theorem cell_center (H : Mesh r T l x y) (h : CellMove i a c x y) (hj : j ≠ i)
    (hf : MatchesMove i j a c F) (z : QAtom) : |chiNat F - logRatio F z| ≤ 7*meshLog r T l := by
  have h0 : 0 ≤ chiNat F := hf.credit.symm ▸ (cell_credit H h hj).1
  have h1 : chiNat F ≤ 1 := by
    rw [hf.credit]
    linarith [(entropy_range h.ha (mem_univ j)).2,
      (entropy_range (weak_valid h.toWeakMove) (mem_univ j)).1,
      log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith [cell_ratio H h hf z,H.one])

theorem cell_variance (H : Mesh r T l x y) (h : CellMove i a c x y) (hj : j ≠ i)
    (hf : MatchesMove i j a c F) :
    ∑ z, atomWeight F z*(chiNat F-logRatio F z)^2 ≤ 32928*(log r)^2/(r^2*T) := by
  have hm : (∑ z, atomWeight F z*logRatio F z) = chiNat F := atom_mean F
  have hw := likelihood_variance _ _ (atom_nn F) (atom_total F)
    (by linarith [H.one] : 0 ≤ 6*meshLog r T l) (cell_ratio H h hf) (atom_exponential F hf.orth)
  dsimp only at hw
  rw [hm] at hw
  simp_rw [show ∀ z, (chiNat F-logRatio F z)^2 = (logRatio F z-chiNat F)^2 from fun z => by ring]
  have hh : 0 ≤ chiNat F := by rw [hf.credit]; exact (cell_credit H h hj).1
  refine hw.trans ((mul_le_mul (show 4*(1+6*meshLog r T l) ≤ 28*meshLog r T l by
    linarith [H.one]) (hf.credit.le.trans (cell_credit H h hj).2.1) hh
      (by linarith [H.one])).trans ?_)
  calc
    _ = 336*(x*(x-y)*meshLog r T l^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left H.second (by norm_num : (0:ℝ) ≤ 336)).trans_eq (by ring)

end
end S7
