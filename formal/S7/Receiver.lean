module

public import S7.Branch

/-! Average monotonicity on every spectator. A direct tangent estimate
on the qubit determinant controls the coherent vacuum term before Jensen. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem det_tangent {x v p u w c : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hb : w + x*u ≤ p) (hc : c^2 ≤ u*w) :
    p*(u/p*x*((p-w)/p-u/p*x)) ≤
      u*(x*(1-2*x)) + p*(x^2+x*v^2) - c*(2*x*v) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have hu' : x*u = 0 := by linarith [mul_nonneg hx hu]
    have hw' : w = 0 := by linarith
    have hc' : c = 0 := by rw [hw',mul_zero] at hc; nlinarith
    rw [hc',← mul_assoc u x,mul_comm u x,hu']
    simp
  apply le_of_mul_le_mul_left _ h
  have hq : 0 ≤ u*w + (p*v)^2 - 2*c*(p*v) := by nlinarith [sq_nonneg (c-p*v)]
  rw [show p*(p*(u/p*x*((p-w)/p-u/p*x))) = u*x*(p-w-u*x) by field_simp]
  linarith only [mul_nonneg hx hq,sq_nonneg (u*x-p*x)]

variable {κ ι : Type*} [Fintype κ] [DecidableEq ι]
    {P : Finset ι} {i j : ι} {a : ι → ℝ}

def detAt (P : Finset ι) (a : ι → ℝ) (j : ι) := a j * ∑ k ∈ P.erase j, a k

theorem det_domain (h : Valid P a) (hj : j ∈ P) : detAt P a j ∈ Set.Icc (0:ℝ) (1/4) := by
  have hx := h.nn j hj
  have hy : 0 ≤ ∑ k ∈ P.erase j, a k := sum_nonneg fun k hk => h.nn k (mem_of_mem_erase hk)
  have hm : a j + ∑ k ∈ P.erase j, a k ≤ 1 := by rw [add_sum_erase _ _ hj]; exact h.norm
  refine ⟨mul_nonneg hx hy,?_⟩
  unfold detAt
  nlinarith [sq_nonneg (a j-∑ k ∈ P.erase j, a k),
    mul_self_le_mul_self (add_nonneg hx hy) hm]

theorem det_average (K : Tri κ) (hi : i ∈ P) (hj : j ∈ P.erase i) (h : Valid P a) :
    (∑ z, born K P i a z * detAt P (child K P i a z) j) ≤ detAt P a j := by
  have hj' := mem_of_mem_erase hj
  have hu : a j ≤ ∑ k ∈ P.erase i, a k :=
    single_le_sum (f:=a) (fun k hk => h.nn k (mem_of_mem_erase hk)) hj
  have hb (z) : vacuumMass K P i a z + a j*alpha K z ≤ born K P i a z :=
    add_le_add_right ((mul_le_mul_of_nonneg_right hu (Complex.normSq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (h.nn i hi) (Complex.normSq_nonneg _)))) _
  have hh := sum_le_sum (s:=univ) (fun z _ => det_tangent (v:=vac P a) (h.nn j hj')
    (born_nn K hi h z) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (hb z)
    (cross_sq K P i a z))
  have he (z) : detAt P (child K P i a z) j =
      alpha K z/born K P i a z*a j*((born K P i a z-vacuumMass K P i a z)/
      born K P i a z-alpha K z/born K P i a z*a j) := by
    rw [detAt,sum_erase_eq_sub hj',child_mass K hi]
    simp only [child,ite_eq_right (mem_erase.mp hj).1]
  simp_rw [he]
  refine hh.trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
    born_total K hi h,cross_total,K.col0,detAt,sum_erase_eq_sub hj']
  have hv : vac P a ^ 2 = 1 - ∑ k ∈ P, a k := sq_sqrt (sub_nonneg.mpr h.norm)
  linear_combination -a j * hv

theorem spectator_entropy (K : Tri κ) (hi : i ∈ P) (hj : j ∈ P.erase i) (h : Valid P a) :
    (∑ z, born K P i a z * partyS P (child K P i a z) j) ≤ partyS P a j := by
  let D := fun z => detAt P (child K P i a z) j
  let p := born K P i a
  have hd (z) : D z ∈ Set.Icc (0:ℝ) (1/4) :=
    det_domain (child_valid K hi h z) (mem_of_mem_erase hj)
  have ht := f_concave.le_map_sum (t:=univ) (w:=p) (p:=D)
    (fun z _ => born_nn K hi h z) (born_total K hi h) (fun z _ => hd z)
  simp only [smul_eq_mul] at ht
  have ha := det_average K hi hj h
  have hd' := det_domain h (mem_of_mem_erase hj)
  have hm : (∑ z, p z * D z) ∈ Set.Icc (0:ℝ) (1/4) :=
    ⟨sum_nonneg fun z _ => mul_nonneg (born_nn K hi h z) (hd z).1,ha.trans hd'.2⟩
  change (∑ z, p z * (f (D z)*log 2)) ≤ f (detAt P a j)*log 2
  simp_rw [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (ht.trans (f_mono hm hd' ha)) log_two_pos.le

theorem potential_average (K : Tri κ) (hr : 2 ≤ P.card) (hi : i ∈ P) (h : Valid P a) :
    ∑ z, born K P i a z * potential P (child K P i a z) ≤ potential P a := by
  have hh := branch_loss K hr hi h
  have h2 : (2:ℝ) ≤ P.card := by exact_mod_cast hr
  have hn : 0 ≤ (P.card-1:ℝ)*(potential P a -
      ∑ z, born K P i a z * potential P (child K P i a z)) := by
    refine le_trans (sub_nonneg.mpr ?_) hh
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun j hj => spectator_entropy K hi hj h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by linarith))

end
end S7
