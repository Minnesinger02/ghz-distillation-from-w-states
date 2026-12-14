module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-! The binary Kraus matrices, the two vacuum amplitudes, phase recovery
and the determinant of the receiver marginal. -/
@[expose] public section
namespace S7
open Matrix Complex
noncomputable section

/-- h=1/sqrt(2), s=±sqrt(u), t=sqrt(1-u). -/
def K (h s t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(h:ℂ), (h:ℂ) * Complex.I * s; 0, (h:ℂ)*t]

theorem kraus_complete (h s t : ℝ) (hh : 2 * h^2 = 1) (hst : s^2+t^2 = 1) :
    (K h s t)ᴴ * K h s t + (K h (-s) t)ᴴ * K h (-s) t = 1 := by
  have hh' : 2 * (h:ℂ)^2 = 1 := by exact_mod_cast hh
  have hst' : (s:ℂ)^2+(t:ℂ)^2 = 1 := by exact_mod_cast hst
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hh'
  · have hI : Complex.I^2 = -1 := Complex.I_sq
    linear_combination hh' + 2*(h:ℂ)^2 * hst' - 2*(h:ℂ)^2*(s:ℂ)^2 * hI

theorem binary_kraus_complete {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let h := Real.sqrt (1/2)
    let s := Real.sqrt u
    let t := Real.sqrt (1-u)
    (K h s t)ᴴ * K h s t + (K h (-s) t)ᴴ * K h (-s) t = 1 := by
  apply kraus_complete
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; norm_num
  · rw [Real.sq_sqrt hu, Real.sq_sqrt (sub_nonneg.mpr hu')]
    ring

def vacuum (v a s : ℝ) : ℂ := (v:ℂ) + Complex.I * s * a

theorem vacuum_norm (v a s : ℝ) :
    Complex.normSq (vacuum v a s) = v^2 + s^2 * a^2 := by
  simp [Complex.normSq_apply, vacuum]
  ring

/-- The spectator term is the total squared amplitude of all the
other excitations. No condition is placed on the sign of s. -/
theorem half_probability (v a s t h spectator : ℝ)
    (hin : v^2 + a^2 + spectator = 1)
    (hst : s^2 + t^2 = 1) (hh : 2*h^2 = 1) :
    h^2 * (Complex.normSq (vacuum v a s) + (t*a)^2 + spectator) = 1/2 := by
  rw [vacuum_norm]
  have e : v^2 + s^2*a^2 + (t*a)^2 + spectator = 1 := by
    linear_combination hin + a^2 * hst
  rw [e]
  linarith

/-- A single controlled global phase and the same excited-state
phase at each party fix the vacuum and every single excitation. -/
theorem phase_recovery (z : ℂ) (hz : z ≠ 0) :
    ∃ p : ℂ, normSq p = 1 ∧ p⁻¹*z = (Real.sqrt (normSq z) : ℂ) ∧
      ∀ w : ℂ, p⁻¹ * (p*w) = w := by
  have H := Complex.normSq_pos.mpr hz
  let t := Real.sqrt (normSq z)
  have ht : 0 < t := Real.sqrt_pos_of_pos H
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ⟨z / t, ?_, ?_, ?_⟩
  · rw [normSq_div, normSq_ofReal, ← pow_two, show t^2 = normSq z from Real.sq_sqrt H.le]
    exact div_self H.ne'
  · change (z/(t:ℂ))⁻¹*z = (t:ℂ)
    field_simp
  · intro w
    exact inv_mul_cancel_left₀ (div_ne_zero hz ht') w

theorem marginal_determinant (a v : ℝ) :
    (1-a^2)*a^2 - (v*a)^2 = a^2 * (1 - v^2 - a^2) := by ring

end
end S7
