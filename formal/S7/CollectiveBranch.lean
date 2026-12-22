module

public import S7.ScopeExamples

/-! The two-copy test in the discussion. Its exact probability is measured on the original input. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000

open scoped InnerProductSpace ComplexConjugate

theorem collective_probability : ‖collRaw‖ ^ 2 = 2 / 9 := by
  let A := reduceTo (0:Fin 3) twoCopyW
  have htr : (↑(‖collRaw‖^2) : ℂ) = ⟪symTwoQubit,A symTwoQubit⟫_ℂ := by
    trans ⟪collRaw,collRaw⟫_ℂ
    · simp [inner_self_eq_norm_sq_to_K]
    rw [slice_inner (0:Fin 3)]
    have hk : collectiveTwoCopy.K true = rankOne ℂ symTwoQubit symTwoQubit := rfl
    simp only [A,reduceTo,sum_apply,inner_sum,collRaw,hk,slice_at,rankOne_apply,
      inner_smul_left,inner_smul_right]
    refine sum_congr rfl fun z _ => ?_
    simp [inner_self_eq_norm_sq_to_K,symTwoQubit_unit,inner_conj_symm,mul_comm]
  let e (b : Bit) : Qubit := EuclideanSpace.single b 1
  let v (b c : Bit) := tensorKet (fun t : Bool => if t then e c else e b)
  have hform : QForm (reduceTo (0:Fin 3) (psi (initial 3))) 0 (1/3) := by
    have hp := initial_valid (show 0 < 3 by omega)
    have hx := w_marginal (0:Fin 3) _ _ (hp.nn 0 (mem_univ _)) (psi_unit hp)
    have hv : ∑ i, initial 3 i = 1 := by norm_num [initial]
    rw [hv] at hx
    simpa [psi,hv,initial] using hx
  have hv (b c d f : Bit) :
      ⟪v b c,A (v d f)⟫_ℂ =
        ⟪e c,reduceTo (0:Fin 3) (psi (initial 3)) (e f)⟫_ℂ *
        ⟪e b,reduceTo (0:Fin 3) (psi (initial 3)) (e d)⟫_ℂ := by
    simp only [v,A,twoCopyW,blockState,collected_form,Fintype.prod_bool,
      Bool.false_eq_true,↓reduceIte]
  have hs : symTwoQubit = (↑(√(2:ℝ)):ℂ)⁻¹ • (v 0 1 + v 1 0) := by
    ext w
    change (if w false ≠ w true then (↑(√(2:ℝ)):ℂ)⁻¹ else 0) =
      (↑(√(2:ℝ)):ℂ)⁻¹ * (v 0 1 w + v 1 0 w)
    simp only [v,tensorKet,WithLp.ofLp_toLp,Fintype.prod_bool,Bool.false_eq_true,↓reduceIte]
    have h (b : Bit) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases h (w false) with h₀ | h₀ <;> rcases h (w true) with h₁ | h₁ <;>
      simp [h₀,h₁,e]
  rw [hs,map_smul,map_add,inner_smul_left,inner_smul_right,
    inner_add_left,inner_add_right,inner_add_right,hv,hv,hv,hv] at htr
  have sq : ((↑(√(2:ℝ)):ℂ)⁻¹)^2 = 1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,sq_sqrt (by norm_num)]
    norm_num
  simp only [map_inv₀,Complex.conj_ofReal] at htr
  norm_num [e,EuclideanSpace.inner_single_left,(hform _).1,(hform _).2] at htr
  apply Complex.ofReal_injective
  push_cast
  linear_combination htr + (4 / 9) * sq

end
end S7
