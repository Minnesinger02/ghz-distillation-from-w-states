module

public import S7.Path
public import S7.Instrument

/-! A triangular two-column pure instrument, including interference of
the vacuum and the sender excitation. No division by a positive branch
probability is invoked at a zero outcome. -/
@[expose] public section
namespace S7
open Finset Real ComplexConjugate
noncomputable section

structure Tri (κ : Type*) [Fintype κ] where
  A : κ → ℂ
  B : κ → ℂ
  C : κ → ℂ
  col0 : ∑ z, Complex.normSq (A z) = 1
  col1 : ∑ z, (Complex.normSq (B z) + Complex.normSq (C z)) = 1
  orth : ∑ z, A z * conj (B z) = 0

variable {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {P : Finset ι} {i : ι} {a : ι → ℝ}

def vac (P : Finset ι) (a : ι → ℝ) := √(1 - ∑ j ∈ P, a j)
def vAmp (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) :=
  (vac P a:ℂ) * K.A z + (√(a i):ℂ) * K.B z
def alpha (K : Tri κ) (z : κ) := Complex.normSq (K.A z)
def gamma (K : Tri κ) (z : κ) := Complex.normSq (K.C z)
def vacuumMass (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) :=
  Complex.normSq (vAmp K P i a z)
def cross (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) :=
  (K.A z * conj (vAmp K P i a z)).re
def born (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) :=
  vacuumMass K P i a z + (a i * gamma K z + (∑ j ∈ P.erase i, a j)*alpha K z)
def child (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) (j : ι) :=
  if j = i then a i * gamma K z / born K P i a z else alpha K z / born K P i a z * a j

theorem gamma_total (K : Tri κ) : ∑ z, gamma K z ≤ 1 :=
  (sum_le_sum (fun z _ => le_add_of_nonneg_left (Complex.normSq_nonneg (K.B z)))).trans_eq
    K.col1

theorem born_nn (K : Tri κ) (hi : i ∈ P) (h : Valid P a) (z : κ) :
    0 ≤ born K P i a z :=
  add_nonneg (Complex.normSq_nonneg _) (add_nonneg
    (mul_nonneg (h.nn i hi) (Complex.normSq_nonneg _))
    (mul_nonneg (sum_nonneg fun j hj => h.nn j (mem_of_mem_erase hj)) (Complex.normSq_nonneg _)))

theorem born_total (K : Tri κ) (hi : i ∈ P) (h : Valid P a) :
    ∑ z, born K P i a z = 1 := by
  have hv : vac P a ^ 2 = 1 - ∑ j ∈ P, a j := sq_sqrt (sub_nonneg.mpr h.norm)
  have ho := congrArg Complex.re K.orth
  rw [Complex.re_sum,Complex.zero_re] at ho
  have he (z) : born K P i a z =
      (vac P a ^ 2 + ∑ j ∈ P.erase i, a j) * Complex.normSq (K.A z) +
      a i * (Complex.normSq (K.B z)+Complex.normSq (K.C z)) +
      (2 * vac P a * √(a i)) * (K.A z * conj (K.B z)).re := by
    unfold born vacuumMass vAmp alpha gamma
    rw [Complex.normSq_add,Complex.normSq_mul,Complex.normSq_mul,
      Complex.normSq_ofReal,Complex.normSq_ofReal,Real.mul_self_sqrt (h.nn i hi)]
    simp only [map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp_rw [he,sum_add_distrib,← mul_sum]
  rw [K.col0,K.col1,ho,hv,sum_erase_eq_sub hi]
  ring

omit [DecidableEq ι] in
theorem cross_total (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) :
    ∑ z, cross K P i a z = vac P a := by
  have ho := congrArg Complex.re K.orth
  rw [Complex.re_sum,Complex.zero_re] at ho
  have he (z) : cross K P i a z = vac P a * Complex.normSq (K.A z) +
      √(a i) * (K.A z * conj (K.B z)).re := by
    simp [cross,vAmp,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  simp_rw [he,sum_add_distrib,← mul_sum]
  rw [K.col0,ho,mul_one,mul_zero,add_zero]

omit [DecidableEq ι] in
theorem cross_sq (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (z : κ) :
    cross K P i a z ^ 2 ≤ alpha K z * vacuumMass K P i a z := by
  rw [alpha,vacuumMass,← Complex.normSq_conj (vAmp K P i a z),← Complex.normSq_mul,
    Complex.normSq_apply,cross,pow_two]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

theorem child_mass (K : Tri κ) (hi : i ∈ P) (a : ι → ℝ) (z : κ) :
    ∑ j ∈ P, child K P i a z j =
      (born K P i a z - vacuumMass K P i a z) / born K P i a z := by
  have he : ∀ j ∈ P.erase i, child K P i a z j = alpha K z/born K P i a z*a j :=
    fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [← add_sum_erase _ _ hi,sum_congr rfl he,← mul_sum,child,ite_eq_left rfl,
    div_mul_eq_mul_div,← add_div]
  unfold born
  rw [add_sub_cancel_left,mul_comm (alpha K z)]

theorem child_valid (K : Tri κ) (hi : i ∈ P) (h : Valid P a) (z : κ) :
    Valid P (child K P i a z) := by
  have hp := born_nn K hi h z
  constructor
  · intro j hj
    unfold child
    split
    · exact div_nonneg (mul_nonneg (h.nn i hi) (Complex.normSq_nonneg _)) hp
    exact mul_nonneg (div_nonneg (Complex.normSq_nonneg _) hp) (h.nn j hj)
  rw [child_mass K hi]
  rcases hp.eq_or_lt with he|hl
  · simp [← he]
  exact (div_le_one hl).mpr (sub_le_self _ (Complex.normSq_nonneg _))

theorem branch_loss (K : Tri κ) (hr : 2 ≤ P.card) (hi : i ∈ P) (h : Valid P a) :
    (∑ j ∈ P.erase i, partyS P a j) -
      (∑ z, born K P i a z * ∑ j ∈ P.erase i, partyS P (child K P i a z) j) ≤
      ((P.card:ℝ)-1)*(potential P a - ∑ z, born K P i a z*potential P (child K P i a z)) :=
  receiver_potential hi hr a univ (born K P i a) (alpha K) (gamma K) (child K P i a)
    h.nn h.norm (fun z _ => born_nn K hi h z) (born_total K hi h)
    (fun _ _ => Complex.normSq_nonneg _) (fun _ _ => Complex.normSq_nonneg _)
    (fun _ _ => le_add_of_nonneg_left (Complex.normSq_nonneg _)) K.col0 (gamma_total K)
    (fun _ _ => ite_eq_left rfl) (fun _ _ _ hj => ite_eq_right (mem_erase.mp hj).1)

end
end S7
