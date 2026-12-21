module

public import S7.LocalData
public import S7.Instrument

/-! Vacuum and single-excitation amplitudes, including the complex
vacuum produced by a coherent weak instrument. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section
abbrev Bit := Fin 2
abbrev Qubit := Register Bit
abbrev Qubits (ι : Type) [Fintype ι] [DecidableEq ι] := Register (ι → Bit)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def excited (i : ι) : ι → Bit := Pi.single i 1

omit [Fintype ι] in
theorem excited_ne_zero (i : ι) : excited i ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [excited] at he

omit [Fintype ι] in
theorem excited_injective : Function.Injective (excited (ι:=ι)) := by
  intro i j h
  by_contra he
  have hh := congrFun h i
  simp [excited,he] at hh

def wKet (z : ℂ) (a : ι → ℝ) : Qubits ι :=
  EuclideanSpace.single 0 z + ∑ i, EuclideanSpace.single (excited i) (↑(√(a i)) : ℂ)

def psi (a : ι → ℝ) := wKet (↑(√(1-∑ i, a i)) : ℂ) a

theorem w_vac (z : ℂ) (a : ι → ℝ) : wKet z a 0 = z := by
  simp [wKet,Ne.symm (excited_ne_zero _)]

theorem w_exc (z : ℂ) (a : ι → ℝ) (i : ι) :
    wKet z a (excited i) = (↑(√(a i)) : ℂ) := by
  simp [wKet,Pi.single_apply,excited_ne_zero,excited_injective.eq_iff]

theorem w_site (z : ℂ) (a : ι → ℝ) (i : ι) (s : ι → Bit) (hs : s i = 1) :
    wKet z a s = if s = excited i then (↑(√(a i)) : ℂ) else 0 := by
  have hz : s ≠ 0 := by intro h; simp [h] at hs
  by_cases h : s = excited i
  · subst s; simp [w_exc]
  have hh j : s ≠ excited j := by
    rintro rfl
    by_cases h' : i = j
    · exact h (by rw [h'])
    simp [excited,h'] at hs
  simp [wKet,h,hz,hh]

theorem w_norm (z : ℂ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ‖wKet z a‖^2 = ‖z‖^2 + ∑ i, a i := by
  have ht : ⟪wKet z a,wKet z a⟫_ℂ = ↑(‖z‖^2 + ∑ i, a i) := by
    conv_lhs => lhs; rw [wKet]
    rw [inner_add_left,sum_inner,EuclideanSpace.inner_single_left,w_vac,
      Complex.conj_mul',Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_single_left,w_exc,Complex.conj_ofReal,← sq,← Complex.ofReal_pow,
      sq_sqrt (ha _)]
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),ht]
  rfl

theorem w_unit (z : ℂ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hz : ‖z‖^2 = 1-∑ i, a i) :
    ‖wKet z a‖ = 1 := by
  nlinarith [w_norm z a ha,norm_nonneg (wKet z a)]

theorem psi_unit {a : ι → ℝ} (ha : Valid univ a) : ‖psi a‖ = 1 := by
  refine w_unit _ _ (fun i => ha.nn i (mem_univ i)) ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (sub_nonneg.mpr ha.norm)]

end
end S7
