module

public import S7.JointTrace
public import S7.ProductFlags
public import Mathlib.Data.Fin.Tuple.Sort

/-! Recover the off-diagonal matrix identities of an ensemble from
its probabilities on all rank-one tests. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {W I J H : Type} [Fintype W] [Fintype I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n m : ℕ}

def spectralSum (p : I → ℝ) (u : I → H) := ∑ i, (p i:ℂ) • rankOne ℂ (u i) (u i)

theorem spectral_form (p : I → ℝ) (u : I → H) (x y : H) :
    ⟪x,spectralSum p u y⟫_ℂ = ∑ i, (p i:ℂ) * (⟪x,u i⟫_ℂ*⟪u i,y⟫_ℂ) := by
  simp only [spectralSum,sum_apply,smul_apply,inner_sum,inner_smul_right,rankOne_apply]
  exact sum_congr rfl fun i _ => by rw [mul_comm ⟪u i,y⟫_ℂ]

theorem spectral_quad (p : I → ℝ) (u : I → H) (x : H) :
    ⟪x,spectralSum p u x⟫_ℂ = ↑(∑ i, p i*‖⟪u i,x⟫_ℂ‖^2) := by
  rw [spectral_form]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]
  exact sum_congr rfl fun i _ => by rw [← inner_conj_symm,Complex.conj_mul']

def MeanGram (p : W → I → ℝ) (u : W → I → H) (q : J → ℝ) (v : J → H) :=
  (∑ w, spectralSum (p w) (u w)) = (Fintype.card W:ℂ) • spectralSum q v

theorem gram_expansion [Nonempty W] {p : W → I → ℝ} {u : W → I → H} {q : J → ℝ}
    {v : J → H} (h : MeanGram p u q v) (x : H) :
    avg (fun w => ∑ i, p w i*‖⟪u w i,x⟫_ℂ‖^2) = ∑ k, q k*‖⟪v k,x⟫_ℂ‖^2 := by
  have he := congrArg (fun T : H →L[ℂ] H => ⟪x,T x⟫_ℂ) h
  simp only [sum_apply,smul_apply,inner_sum,inner_smul_right,spectral_quad,
    ← Complex.ofReal_sum] at he
  have hc : (Fintype.card W:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [avg,div_eq_iff hc,mul_comm]
  apply Complex.ofReal_injective
  rwa [Complex.ofReal_mul,Complex.ofReal_natCast]

theorem flags_gram (F : Flags W H n m) : MeanGram F.p F.u F.q F.v := by
  let A := ∑ w, spectralSum (F.p w) (F.u w)
  let B := (Fintype.card W:ℂ) • spectralSum F.q F.v
  have h (x : H) : ⟪x,A x⟫_ℂ = ⟪x,B x⟫_ℂ := by
    have he := F.expansion x
    change avg (fun w => ∑ i, F.p w i*vectorState (F.u w i) (rankOne ℂ x x)) = _ at he
    simp only [overlap_effect,norm_inner_symm x,avg] at he
    have ht : (∑ w, ∑ i, F.p w i*‖⟪F.u w i,x⟫_ℂ‖^2) =
        (Fintype.card W:ℝ)*(∑ k, F.q k*‖⟪F.v k,x⟫_ℂ‖^2) := by
      by_cases h0 : Fintype.card W = 0
      · have : IsEmpty W := Fintype.card_eq_zero_iff.mp h0
        simp
      rw [mul_comm]
      exact (div_eq_iff (by exact_mod_cast h0 : (Fintype.card W:ℝ) ≠ 0)).mp he
    simp only [A,B,sum_apply,smul_apply,inner_sum,inner_smul_right,spectral_quad,
      ← Complex.ofReal_sum,ht,Complex.ofReal_mul,Complex.ofReal_natCast]
  have he : A.toLinearMap = B.toLinearMap := by
    apply (ext_inner_map _ _).mp
    intro x
    change ⟪A x,x⟫_ℂ = ⟪B x,x⟫_ℂ
    rw [← inner_conj_symm,h,inner_conj_symm]
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

end
end S7
