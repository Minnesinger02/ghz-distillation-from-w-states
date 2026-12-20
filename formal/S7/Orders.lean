module

public import S7.Orbit
public import S7.Sampling
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Fin

/-! Section 5, step 1. Diagonal coordinates record the sender and off-diagonal
coordinates record that a given receiver has already moved. -/
@[expose] public section
namespace S7
open Equiv Finset
noncomputable section
variable {r : ℕ}

def orderFeature (σ : Perm (Fin r)) (a : Fin r × Fin r × Fin r) : ℝ :=
  if σ a.1 = a.2.1 then
    if a.2.2 = a.2.1 then 1 else if σ.symm a.2.2 < a.1 then 1 else 0
  else 0

theorem order_mean (hr : 2 ≤ r) (k i j : Fin r) :
    avg (fun σ => orderFeature σ (k,i,j)) =
      if j = i then 1/(r:ℝ) else k.val/((r:ℝ)*(r-1)) := by
  have h : avg (fun σ : Perm (Fin r) => if σ k = i then (1:ℝ) else 0) = 1/r := by
    rw [perm_one k (fun u => if u = i then (1:ℝ) else 0)]
    simp [avg]
  by_cases hj : j = i
  · simpa [orderFeature,hj] using h
  let v := fun l : Fin r => if l < k then (1:ℝ) else 0
  have hv : (∑ l ∈ univ.erase k, v l) = k.val := by
    rw [sum_erase_eq_sub (mem_univ k)]
    have ht : univ.filter (fun l => l < k) = Iio k := by ext; simp
    simp [v,ht]
  have hp := role_average k i j v hj
  rw [Fintype.card_fin,hv] at hp
  simp only [orderFeature,hj,ite_false]
  change roleSum k i j v / _ = _
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  rw [← mul_left_cancel_iff_of_pos (show 0 < (r:ℝ)-1 by linarith),← mul_div_assoc,hp,
    mul_comm _ (↑k.val:ℝ),mul_div_assoc]
  unfold avg at h
  rw [h]
  field_simp

theorem sparse_orders (hr : 2 ≤ r) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → Perm (Fin r)) (w : ι → ℝ),
      Fintype.card ι ≤ r^3+1 ∧ (∀ a, 0 < w a) ∧ ∑ a, w a = 1 ∧
      ∀ k i j, ∑ a, w a * orderFeature (σ a) (k,i,j) =
        if j = i then 1/(r:ℝ) else k.val/((r:ℝ)*(r-1)) := by
  let F := orderFeature (r:=r)
  have hc := univ.centerMass_mem_convexHull (s:=Set.range F) (z:=F)
    (w:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (by simp; positivity)
    (fun a _ => Set.mem_range_self a)
  obtain ⟨ι,hi,z,w,hz,ha,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hc
  choose σ hσ using fun a => hz (Set.mem_range_self a)
  refine ⟨ι,hi,σ,w,?_,hw,hs,?_⟩
  · refine ha.card_le_finrank_succ.trans (Nat.succ_le_succ ?_)
    simpa [Module.finrank_pi,pow_succ,mul_assoc] using
      (vectorSpan ℝ (Set.range z)).finrank_le
  intro k i j
  have hx := congrFun he (k,i,j)
  rw [← order_mean hr]
  simp only [centerMass,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hσ,sum_const,card_univ,
    nsmul_eq_mul,mul_one,one_mul] at hx
  rw [avg,div_eq_inv_mul]
  exact hx

theorem rounded_group {ι : Type} [Fintype ι] (σ : ι → Perm (Fin r)) (w : ι → ℝ)
    (n : ℕ) (k i : Fin r) (hw : ∀ a, 0 < w a)
    (hu : ∑ a, w a * orderFeature (σ a) (k,i,i) = 1/(r:ℝ)) :
    (∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ) * inGroup k i (σ a)) ≤ n/(r:ℝ) := by
  have he : ∑ a, (n:ℝ)*w a * inGroup k i (σ a) = n/(r:ℝ) := by
    simp only [orderFeature,ite_true] at hu
    simp only [mul_assoc,inGroup,← mul_sum,hu,mul_one_div]
  refine le_trans (sum_le_sum fun a _ => ?_) he.le
  have := hw a
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
    (by unfold inGroup; split <;> norm_num)

theorem rounding_cost {ι : Type} [Fintype ι] (w d : ι → ℝ) (n : ℕ) {L : ℝ}
    (hd : ∀ a, 0 ≤ d a) (hb : ∀ a, d a ≤ L) :
    (n:ℝ)*(∑ a, w a*d a) - (∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ)*d a) ≤ Fintype.card ι * L := by
  rw [mul_sum,← sum_sub_distrib,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a _
  rw [← mul_assoc,← sub_mul]
  exact (mul_le_of_le_one_left (hd a) (by linarith [Nat.lt_floor_add_one (n*w a)])).trans (hb a)

end
end S7
