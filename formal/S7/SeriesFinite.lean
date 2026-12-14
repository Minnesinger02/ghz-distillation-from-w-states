module

public import S7.Coefficients
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A finite-sum proof behind (35). Pair each coefficient with its
transpose and bound a rectangular truncation by a triangular truncation.
All indices are natural, including the zero indices. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

def anti (u v : ℝ) (i j : ℕ) := u^i*v^j-v^i*u^j

theorem anti_nonneg {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) {i j : ℕ}
    (hij : j ≤ i) : 0 ≤ anti u v i j := by
  have hu' := le_trans hv hu
  have h := sub_nonneg.mpr (pow_le_pow_left₀ hv hu (i-j))
  convert mul_nonneg (mul_nonneg (pow_nonneg hu' j) (pow_nonneg hv j)) h using 1
  unfold anti
  conv_lhs =>
    rw [show i = j+(i-j) by omega, pow_add, pow_add]
  ring

/-- Multiplication of two binomial differences. -/
theorem product_differences (u v : ℝ) (p q : ℕ) :
    (u^(p+1)-v^(p+1))*(u^(q+1)-v^(q+1)) =
    (u-v)*∑ j ∈ range (min p q+1), anti u v (p+q+1-j) j := by
  induction p generalizing q with
  | zero => simp [anti]
  | succ p ih =>
    cases q with
    | zero =>
      simp [anti]
      ring
    | succ q =>
      rw [show min (p+1) (q+1) = min p q + 1 by omega, sum_range_succ']
      have h :
          (∑ j ∈ range (min p q+1), anti u v (p+1+(q+1)+1-(j+1)) (j+1)) =
          u*v*∑ j ∈ range (min p q+1), anti u v (p+q+1-j) j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        unfold anti
        rw [show p+1+(q+1)+1-(j+1) = p+q+1-j+1 by omega]
        simp only [pow_succ]
        ring
      rw [h, mul_add, mul_left_comm (u-v) (u*v), ← ih]
      simp only [anti, Nat.sub_zero, pow_zero, pow_add, pow_one]
      ring

theorem triangle_pair (F : ℕ → ℕ → ℝ) (h : ∀ i, F i i = 0) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, F i j) =
    ∑ i ∈ range N, ∑ j ∈ range i, (F i j + F j i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i => ∑ j ∈ range i, (F i j + F j i))]
    simp only [sum_range_succ (F _) n, sum_add_distrib, h, add_zero]
    rw [ih]
    simp only [sum_add_distrib]
    ring

def trunc (a : ℕ → ℝ) (u : ℝ) (N : ℕ) := ∑ n ∈ range N, a n*u^n

def gc (n : ℕ) := ((n:ℝ)+2)*b n

theorem trunc_difference (a : ℕ → ℝ) (u v : ℝ) (N : ℕ) :
    trunc a u (N+1) - trunc a v (N+1) =
    ∑ i ∈ range N, a (i+1)*(u^(i+1)-v^(i+1)) := by
  unfold trunc
  rw [sum_range_succ', sum_range_succ' (fun i => a i*v^i), pow_zero, pow_zero, add_sub_add_right_eq_sub]
  simp only [mul_sub, sum_sub_distrib]

theorem trunc_left (u v : ℝ) (N : ℕ) :
    2*(trunc gc u N * trunc b v N - trunc gc v N * trunc b u N) =
    ∑ i ∈ range N, ∑ j ∈ range i, ∑ _k ∈ range (i-j), 2*b i*b j*anti u v i j := by
  let F := fun i j => 2*(gc i*u^i*(b j*v^j)-gc i*v^i*(b j*u^j))
  have h : ∀ i, F i i = 0 := by intro i; unfold F; ring
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range N, F i j := by
      simp only [trunc, F, sum_mul, mul_sum, ← sum_sub_distrib]
      rw [sum_comm]
    _ = _ := by
      rw [triangle_pair F h N]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (le_of_lt (mem_range.mp hj))]
      unfold F gc anti
      ring

theorem b_pos (n : ℕ) : 0 < b n := by unfold b; positivity

/-- The injection from (p,q,j) to (p+q+1-j,j,p-j). The omitted terms in the larger
triangle are nonnegative. -/
theorem trunc_match {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (N : ℕ) :
    (∑ p ∈ range N, ∑ q ∈ range N, ∑ j ∈ range (min p q+1),
      c (p+1) * b (q+1) * anti u v (p+q+1-j) j) ≤
    ∑ i ∈ range (2*N), ∑ j ∈ range i, ∑ _k ∈ range (i-j), 2*b i*b j*anti u v i j := by
  let e : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    fun ⟨p,q,j⟩ => ⟨p+q+1-j,j,p-j⟩
  have hlt (p q j : ℕ) (hp : p < N) (hq : q < N) (hj : j < min p q + 1) :
      p+q+1-j < 2*N ∧ j < p+q+1-j ∧ p-j < p+q+1-j-j := by omega
  simp only [sum_sigma']
  apply sum_le_sum_of_injOn e
  · rintro ⟨p,q,j⟩ hp ⟨p',q',j'⟩ hp' he
    simp only [mem_coe, mem_sigma, mem_range] at hp hp'
    simp [e] at he
    congr 1
    · omega
    · congr 1 <;> omega
  · intro x hx
    obtain ⟨⟨p,q,j⟩,hm,rfl⟩ := mem_image.mp hx
    simp only [mem_sigma, mem_range] at hm
    simpa [e] using hlt p q j hm.1 hm.2.1 hm.2.2
  · rintro ⟨p,q,j⟩ hm
    simp only [mem_sigma, mem_range] at hm
    have h := hlt p q j hm.1 hm.2.1 hm.2.2
    apply mul_le_mul_of_nonneg_right _ (anti_nonneg hv hu h.2.1.le)
    have h' := inner_coefficient j (p-j) (q-j)
    rw [show j+(p-j)+1=p+1 by omega, show j+(q-j)+1=q+1 by omega,
        show p+1+(q-j)=p+q+1-j by omega] at h'
    exact h'
  · rintro ⟨i,j,k⟩ hm _
    simp only [mem_sigma, mem_range] at hm
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (b_pos i).le) (b_pos j).le)
      (anti_nonneg hv hu hm.2.1.le)

theorem trunc_bound {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (N : ℕ) :
    (trunc c u (N+1) - trunc c v (N+1)) * (trunc b u (N+1) - trunc b v (N+1)) ≤
    (u-v)*(2*(trunc gc u (2*N) * trunc b v (2*N) - trunc gc v (2*N) * trunc b u (2*N))) := by
  rw [trunc_left, trunc_difference, trunc_difference]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (trunc_match hv hu N) (sub_nonneg.mpr hu))
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum]
  linear_combination c (p+1) * b (q+1) * product_differences u v p q

end
end S7
