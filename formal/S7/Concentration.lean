module

public import S7.Rates
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Variance from a likelihood-ratio moment and a direct exponential
tail bound for independent finite alphabets, including nonidentical laws. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

theorem likelihood_point {z K : ℝ} (h : |z| ≤ K) :
    z^2 ≤ 4*(1+K)*(exp (-z)-1+z) := by
  have hk := (abs_nonneg _).trans h
  have hn : 0 ≤ exp (-z)-1+z := by linarith [add_one_le_exp (-z)]
  rcases le_or_gt z 2 with hz|hz
  · have hs := pow_le_pow_left₀ (by linarith : 0 ≤ -z/2+1) (add_one_le_exp (-z/2)) 2
    rw [sq, sq (exp _), ← exp_add, show -z/2+-z/2 = -z by ring] at hs
    nlinarith [mul_nonneg hk hn]
  have he := (le_abs_self z).trans h
  nlinarith [mul_nonneg hk (exp_pos (-z)).le]

theorem likelihood_variance {Ω : Type} [Fintype Ω] (p z : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ i, |z i| ≤ K)
    (hm : ∑ i, p i * exp (-z i) ≤ 1) :
    let μ := ∑ i, p i*z i
    ∑ i, p i*(z i-μ)^2 ≤ 4*(1+K)*μ := by
  intro μ
  have h := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (likelihood_point (hb i)) (hp i)
  simp_rw [mul_left_comm (p _) (4*(1+K)),← mul_sum,mul_add,mul_sub,
    mul_one,sum_add_distrib,sum_sub_distrib,hs] at h
  have hv : (∑ i, p i*(z i-μ)^2) = (∑ i, p i*z i^2)-μ^2 := by
    simp_rw [show ∀ i, p i*(z i-μ)^2 = p i*z i^2 - 2*μ*(p i*z i) + μ^2*p i
      from fun i => by ring,sum_add_distrib,sum_sub_distrib,← mul_sum,hs]
    change _ - 2*μ*μ + μ^2*1 = _
    ring
  rw [hv]
  unfold μ at *
  linarith only [h,sq_nonneg (∑ i, p i * z i),mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 4*(1+K) by positivity)]

theorem mgf_local {Ω : Type} [Fintype Ω] (p x : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hm : ∑ i, p i*x i = 0)
    {s : ℝ} (hb : ∀ i, |s*x i| ≤ 1) :
    (∑ i, p i*exp (s*x i)) ≤ exp (s^2 * ∑ i, p i*x i^2) := by
  have h (i) : exp (s*x i) ≤ 1 + s*x i + s^2*x i^2 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb i))).2
    nlinarith
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
  simp_rw [mul_add,mul_one,mul_left_comm (p _) s,mul_left_comm (p _) (s^2),
    sum_add_distrib,← mul_sum,hs,hm,mul_zero,add_zero] at ht
  exact ht.trans (by rw [add_comm]; exact add_one_le_exp _)

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] [DecidableEq ι]

def badMass (p x : ι → Ω → ℝ) (t : ℝ) :=
  ∑ ω : ι → Ω, if t < ∑ i, x i (ω i) then ∏ i, p i (ω i) else 0

def sumVar (p x : ι → Ω → ℝ) := ∑ i, ∑ j, p i j * (x i j)^2

theorem product_chernoff (p x : ι → Ω → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∀ i, ∑ j, p i j = 1) (hm : ∀ i, ∑ j, p i j*x i j = 0)
    {s : ℝ} (hs' : 0 ≤ s) (hb : ∀ i j, |s*x i j| ≤ 1) (t : ℝ) :
    badMass p x t ≤ exp (s^2*sumVar p x-s*t) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),badMass,sum_mul]
  let f := fun i j => p i j*exp (s*x i j)
  have he : (∏ i, ∑ j, f i j) ≤ exp (s^2*sumVar p x) := by
    rw [sumVar,mul_sum,exp_sum]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => mul_nonneg (hp i j) (exp_pos _).le)
      (fun i _ => mgf_local (p i) (x i) (hp i) (hs i) (hm i) (hb i))
  refine le_trans ?_ he
  rw [Fintype.prod_sum]
  refine sum_le_sum fun ω _ => ?_
  unfold f
  rw [prod_mul_distrib,← exp_sum,← mul_sum]
  have hn : 0 ≤ ∏ i, p i (ω i) := prod_nonneg fun i _ => hp i _
  split
  next h => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h.le hs')) hn
  rw [zero_mul]
  exact mul_nonneg hn (exp_pos _).le

theorem product_tail (p x : ι → Ω → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hs : ∀ i, ∑ j, p i j = 1) (hm : ∀ i, ∑ j, p i j*x i j = 0)
    {t a K : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : ∀ i j, |x i j| ≤ K)
    (h1 : 4*a*sumVar p x ≤ t^2) (h2 : 2*a*K ≤ t) :
    badMass p x t ≤ exp (-a) := by
  let s := 2*a/t
  have hp' : 0 < s := by unfold s; positivity
  have hb' (i j) : |s*x i j| ≤ 1 := by
    rw [abs_mul,abs_of_pos hp']
    refine (mul_le_mul_of_nonneg_left (hb i j) hp'.le).trans ?_
    rw [show s=2*a/t from rfl,div_mul_eq_mul_div,div_le_one ht]
    exact h2
  refine (product_chernoff p x hp hs hm hp'.le hb' t).trans (exp_le_exp.mpr ?_)
  unfold s
  rw [div_mul_cancel₀ _ ht.ne',div_pow,div_mul_eq_mul_div,sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 ha.le]

end
end S7
