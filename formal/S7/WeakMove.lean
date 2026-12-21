module

public import S7.QubitEntropy

/-! The two coherent outcomes. The local maps below omit the common
factor 1/√2, which is included by flagged. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i : ι}

structure WeakMove (i : ι) (a c : ι → ℝ) : Prop where
  ha : Valid univ a
  pos : 0 < a i
  nn : 0 ≤ c i
  le : c i ≤ a i
  fixed : ∀ j, j ≠ i → c j = a j

def tilt (i : ι) (a c : ι → ℝ) (b : Bit) :=
  if b = 0 then √((a i-c i)/a i) else -√((a i-c i)/a i)

def stay (i : ι) (a c : ι → ℝ) := √(c i / a i)

def phaseVac (i : ι) (a c : ι → ℝ) (b : Bit) :=
  vacuum (√(1-∑ j, a j)) (√(a i)) (tilt i a c b)

def branchKet (i : ι) (a c : ι → ℝ) (b : Bit) := wKet (phaseVac i a c b) c

theorem weak_total (h : WeakMove i a c) : (∑ j, c j) = (∑ j, a j) - a i + c i := by
  rw [← add_sum_erase _ c (mem_univ i),← add_sum_erase _ a (mem_univ i)]
  rw [sum_congr (s₁:=univ.erase i) rfl (fun j hj => h.fixed j (mem_erase.mp hj).1)]
  ring

theorem weak_valid (h : WeakMove i a c) : Valid univ c := by
  refine ⟨fun j hj => ?_,?_⟩
  · by_cases e : j = i
    · subst j; exact h.nn
    rw [h.fixed _ e]
    exact h.ha.nn _ hj
  rw [weak_total h]
  linarith [h.le,h.ha.norm]

omit [Fintype ι] [DecidableEq ι] in
theorem tilt_zero (i : ι) (a c : ι → ℝ) : tilt i a c 1 = -tilt i a c 0 := by simp [tilt]

omit [DecidableEq ι] in
theorem tilt_sq (h : WeakMove i a c) (b : Bit) : tilt i a c b ^ 2 = (a i-c i)/a i := by
  unfold tilt
  split <;> simp [sq_sqrt (div_nonneg (sub_nonneg.mpr h.le) h.pos.le)]

omit [DecidableEq ι] in
theorem weak_scales (h : WeakMove i a c) :
    tilt i a c 0 ^ 2 + stay i a c ^ 2 = 1 ∧ stay i a c * √(a i) = √(c i) := by
  rw [tilt_sq h,stay,sq_sqrt (div_nonneg h.nn h.pos.le),← add_div,sub_add_cancel,
    div_self h.pos.ne',sqrt_div h.nn,div_mul_cancel₀ _ (sqrt_pos.mpr h.pos).ne']
  exact ⟨rfl,rfl⟩

theorem vacuum_weight (h : WeakMove i a c) (b : Bit) :
    ‖phaseVac i a c b‖^2 = 1-∑ j, c j := by
  rw [← Complex.normSq_eq_norm_sq,phaseVac,vacuum_norm,sq_sqrt (sub_nonneg.mpr h.ha.norm),
    tilt_sq h,sq_sqrt h.pos.le,div_mul_cancel₀ _ h.pos.ne',weak_total h]
  ring

theorem branch_unit (h : WeakMove i a c) (b : Bit) : ‖branchKet i a c b‖ = 1 :=
  w_unit _ _ (fun j => (weak_valid h).nn j (mem_univ _)) (vacuum_weight h b)

omit [DecidableEq ι] in
theorem phase_mean (i : ι) (a c : ι → ℝ) :
    phaseVac i a c 0 + phaseVac i a c 1 = 2*↑(√(1-∑ j, a j)) := by
  simp only [phaseVac,vacuum,tilt_zero,Complex.ofReal_neg]
  ring

theorem mean_marginal (h : WeakMove i a c) {j : ι} (hj : j ≠ i) :
    reduceTo j (branchKet i a c 0) + reduceTo j (branchKet i a c 1) =
      (2:ℂ) • reduceTo j (psi a) := by
  have ha := w_marginal j _ a (h.ha.nn _ (mem_univ j)) (psi_unit h.ha)
  have hb b := w_marginal j _ c ((weak_valid h).nn _ (mem_univ j)) (branch_unit h b)
  have he := phase_mean i a c
  have he' := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,map_ofNat,Complex.conj_ofReal] at he'
  ext x k
  fin_cases k
  · change reduceTo j (branchKet i a c 0) x 0 + reduceTo j (branchKet i a c 1) x 0 =
      2 * reduceTo j (psi a) x 0
    rw [show reduceTo j (branchKet i a c 0) x 0 = _ from (hb 0 x).1,
      show reduceTo j (branchKet i a c 1) x 0 = _ from (hb 1 x).1,
      show reduceTo j (psi a) x 0 = _ from (ha x).1,h.fixed _ hj]
    linear_combination (↑(√(a j))*x 1)*he
  change reduceTo j (branchKet i a c 0) x 1 + reduceTo j (branchKet i a c 1) x 1 =
    2 * reduceTo j (psi a) x 1
  rw [show reduceTo j (branchKet i a c 0) x 1 = _ from (hb 0 x).2,
    show reduceTo j (branchKet i a c 1) x 1 = _ from (hb 1 x).2,
    show reduceTo j (psi a) x 1 = _ from (ha x).2,h.fixed _ hj,Complex.conj_ofReal]
  linear_combination (↑(√(a j))*x 0)*he'

end
end S7
