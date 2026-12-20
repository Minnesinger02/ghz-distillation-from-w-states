module

public import S7.Triangle
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Jensen for the integrated kernel (33) and the local update used in
(29). Heights instantiates the representation and proves integrability. -/
@[expose] public section
namespace S7
open Finset MeasureTheory
noncomputable section

/-- alpha and gamma are squared column coefficients. Include zero-mass
outcomes using totalized division. The positive spectator weight B is
essential for the mean rescaling identity. -/
theorem branch_means {ι : Type*} (I : Finset ι) (p alpha gamma : ι → ℝ)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 < B)
    (hα : ∀ i ∈ I, 0 ≤ alpha i) (hγ : ∀ i ∈ I, 0 ≤ gamma i)
    (hbound : ∀ i ∈ I, B*alpha i ≤ p i)
    (h₁ : ∑ i ∈ I, alpha i = 1) (h₂ : ∑ i ∈ I, gamma i ≤ 1) :
    (∑ i ∈ I, p i*(alpha i / p i)) = 1 ∧
    (∑ i ∈ I, p i*(A*gamma i / p i)) ≤ A := by
  constructor
  · refine Eq.trans (sum_congr rfl ?_) h₁
    intro i hi
    by_cases hp : p i = 0
    · have H := hbound i hi
      have az : alpha i = 0 := by nlinarith [hα i hi]
      simp [az]
    field_simp
  · apply le_trans _ (show A*(∑ i ∈ I, gamma i) ≤ A by nlinarith)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    by_cases hp : p i = 0
    · rw [hp,zero_mul]
      exact mul_nonneg ha (hγ i hi)
    exact le_of_eq (by field_simp)

theorem kernel_jensen {ι : Type*} (I : Finset ι) (p a s : ι → ℝ)
    (A X z : ℝ) (hz : 0 ≤ z) (h : (A,X) ∈ triangle z)
    (hs : ∀ i ∈ I, (a i,s i*X) ∈ triangle z)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hn : ∑ i ∈ I, p i = 1)
    (haa : ∑ i ∈ I, p i*a i ≤ A) (hss : ∑ i ∈ I, p i*s i = 1) :
    kernelK z A X ≤ ∑ i ∈ I, p i*kernelK z (a i) (s i*X) := by
  have jc := (kernel_convex hz).map_sum_le (p:=fun i => (a i,s i*X)) hp hn hs
  simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at jc
  have hh : ∑ i ∈ I, p i*(s i*X) = X := by
    simp only [← mul_assoc, ← sum_mul, hss, one_mul]
  rw [hh] at jc
  exact le_trans (kernelK_anti hz (sum_nonneg fun i hi =>
    mul_nonneg (hp i hi) (hs i hi).1) haa h) jc

/-- v indexes heights. The measure can include the nonnegative density
m(v)/v, restricted to the heights where m(v)>0. -/
theorem integrated_kernel_jensen {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : Finset ι) (p a s : ι → ℝ)
    (A : ℝ) (X z : Ω → ℝ) (hz : ∀ v, 0 ≤ z v)
    (h : ∀ v, (A,X v) ∈ triangle (z v))
    (hs : ∀ v, ∀ i ∈ I, (a i,s i*X v) ∈ triangle (z v))
    (hp : ∀ i ∈ I, 0 ≤ p i) (hn : ∑ i ∈ I, p i = 1)
    (haa : ∑ i ∈ I, p i*a i ≤ A) (hss : ∑ i ∈ I, p i*s i = 1)
    (hi : Integrable (fun v => kernelK (z v) A (X v)) μ)
    (hj : ∀ i ∈ I, Integrable (fun v => kernelK (z v) (a i) (s i*X v)) μ) :
    (∫ v, kernelK (z v) A (X v) ∂μ) ≤
      ∑ i ∈ I, p i * ∫ v, kernelK (z v) (a i) (s i*X v) ∂μ := by
  have hji : ∀ i ∈ I, Integrable (fun v => p i*kernelK (z v) (a i) (s i*X v)) μ :=
    fun i ih => (hj i ih).const_mul (p i)
  have H := integral_mono hi (integrable_finsetSum I hji)
    (fun v => kernel_jensen I p a s A (X v) (z v) (hz v) (h v) (hs v) hp hn haa hss)
  rw [integral_finsetSum I hji] at H
  simpa only [integral_const_mul] using H

/-- The algebra taking the expected U inequality to (29). R is the sum
of the nonsender entropies, measured in the same units as U. -/
theorem local_receiver_bound {ι : Type*} (I : Finset ι) (p r v u : ι → ℝ)
    (b R V U : ℝ) (before : b*V = R-U)
    (after : ∀ i ∈ I, b*v i = r i-u i)
    (jensen : U ≤ ∑ i ∈ I, p i*u i) :
    R-(∑ i ∈ I, p i*r i) ≤ b*(V-∑ i ∈ I, p i*v i) := by
  have h : b*(∑ i ∈ I, p i*v i) = ∑ i ∈ I, p i*(r i-u i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_left_comm,after i hi]
  simp only [mul_sub,sum_sub_distrib] at h
  linarith

end
end S7
