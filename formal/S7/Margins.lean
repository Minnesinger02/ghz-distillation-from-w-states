module

public import S7.Grid
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Turning a sum of credits into fixed strict margins and integer
targets. The separate metric argument concerns contractive maps. -/
@[expose] public section
namespace S7
open Finset Filter Topology
noncomputable section

theorem strict_allocation {ι : Type*} (I : Finset ι) (c : ι → ℝ) {R : ℝ}
    (h : R < ∑ i ∈ I, c i) :
    ∃ y : ι → ℝ, (∀ i ∈ I, 0 ≤ y i ∧ (y i = 0 ∨ y i < c i)) ∧
      R < ∑ i ∈ I, y i := by
  let d := ((∑ i ∈ I, c i)-R)/((I.card:ℝ)+1)
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨fun i => max 0 (c i-d), ?_, ?_⟩
  · intro i _
    refine ⟨le_max_left _ _, ?_⟩
    rcases le_total (c i-d) 0 with h|h
    · exact Or.inl (max_eq_left h)
    right
    exact (max_eq_right h).trans_lt (sub_lt_self _ hd)
  · apply lt_of_lt_of_le _ (sum_le_sum (s:=I) (fun i _ => le_max_right 0 (c i-d)))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have e : ((I.card:ℝ)+1)*d=(∑ i ∈ I, c i)-R := by unfold d; field_simp
    linarith

theorem rounding_eventually {ι : Type*} (I : Finset ι) (y : ι → ℝ) {R : ℝ}
    (hr : 0 ≤ R) (h : R < ∑ i ∈ I, y i) :
    ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)*R⌋₊ ≤ ∑ i ∈ I, ⌊(n:ℝ)*y i⌋₊ := by
  have hd := sub_pos.mpr h
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((I.card:ℝ)/((∑ i ∈ I, y i)-R)))] with n hn
  have hc := (div_le_iff₀ hd).mp hn
  have hb : (∑ i ∈ I, (n:ℝ)*y i) ≤ ∑ i ∈ I, ((⌊(n:ℝ)*y i⌋₊:ℝ)+1) :=
    sum_le_sum fun i _ => (Nat.lt_floor_add_one _).le
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hb
  have he : (⌊(n:ℝ)*R⌋₊:ℝ) ≤ ((∑ i ∈ I, ⌊(n:ℝ)*y i⌋₊:ℕ):ℝ) := by
    rw [Nat.cast_sum]
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr)]
  exact_mod_cast he

def steps (b q : ℕ) := Ico q (q^2) ×ˢ range (b+1)

def stepCredit {b : ℕ} (hb : 2 ≤ b) (q : ℕ) (i : ℕ × ℕ) :=
  let d := gridSize b (q^2)
  (receivers b i.2).inf' (receivers_nonempty hb i.2)
    (fun j => loss b i.2 j ((i.1:ℝ)*d) d)

theorem sum_step_credit {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    (∑ i ∈ steps b q, stepCredit hb q i) = credit hb q (q^2) := by
  unfold steps
  rw [sum_product]
  rfl

/-- One finite schedule and one set of per-step rates work for all
sufficiently large block lengths. Each step has either a strict margin
below its actual minimum, or an exact zero-bit announcement. -/
theorem schedule_integer_targets {b : ℕ} (hb : 2 ≤ b) {R : ℝ}
    (hr : 0 ≤ R) (h : R < rate ((b:ℝ)+1)) :
    ∃ (q : ℕ) (y : ℕ × ℕ → ℝ), 2 ≤ q ∧
      (∀ i ∈ steps b q, 0 ≤ y i ∧ (y i = 0 ∨ y i < stepCredit hb q i)) ∧
      ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)*R⌋₊ ≤ ∑ i ∈ steps b q, ⌊(n:ℝ)*y i⌋₊ := by
  obtain ⟨q,hq,hq'⟩ := ((eventually_ge_atTop 2).and (eventually_above hb R h)).exists
  rw [← sum_step_credit] at hq'
  obtain ⟨y,hy,hy'⟩ := strict_allocation _ _ hq'
  exact ⟨q,y,hq,hy,rounding_eventually _ y hr hy'⟩

/-- Error propagation for any finite sequence of contractive maps.
Ideal and actual states can live in a common ambient metric space. -/
theorem composite_distance {E : Type*} [PseudoMetricSpace E]
    (T : ℕ → E → E) (actual ideal : ℕ → E) (e : ℕ → ℝ) (m : ℕ)
    (start : actual 0 = ideal 0)
    (next : ∀ k < m, actual (k+1) = T k (actual k))
    (contract : ∀ k < m, ∀ x y, dist (T k x) (T k y) ≤ dist x y)
    (test : ∀ k < m, dist (T k (ideal k)) (ideal (k+1)) ≤ e k) :
    dist (actual m) (ideal m) ≤ ∑ k ∈ range m, e k := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    have hh := ih (fun k h => next k (by omega)) (fun k h => contract k (by omega))
      (fun k h => test k (by omega))
    rw [next m (by omega), sum_range_succ]
    exact (dist_triangle _ (T m (ideal m)) _).trans
      (add_le_add ((contract m (by omega) _ _).trans hh) (test m (by omega)))

theorem fixed_schedule_errors (e : ℕ → ℕ → ℝ) (m : ℕ)
    (h : ∀ k < m, Tendsto (e k) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range m, e k n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (range m) (f:=e) (a:=fun _ => 0)
    (fun k hk => h k (mem_range.mp hk))

end
end S7
