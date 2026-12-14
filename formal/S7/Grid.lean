module

public import S7.Step

/-! A family of explicit symmetric decrease schedules. We use q²
sweeps in the mesh, announce the flags in the first sweep for zero
credit, and stop at the grid point immediately below q. -/
@[expose] public section
namespace S7
open Finset Filter Topology
noncomputable section

def Dmax (b : ℕ) : ℝ := (b:ℝ)*(1/((b:ℝ)+1))^2

def gridSize (b m : ℕ) : ℝ := 1 / ((b:ℝ)+1) / (m:ℝ)

def gridFactor (b q : ℕ) : ℝ :=
  ((q:ℝ)-1) / ((b:ℝ)*(2*(q:ℝ)+1))

def credit {b : ℕ} (hb : 2 ≤ b) (q m : ℕ) : ℝ :=
  ∑ i ∈ Ico q m, sweepCredit hb ((i:ℝ)*gridSize b m) (gridSize b m)

theorem Dmax_le (b : ℕ) : Dmax b ≤ 1/4 := by
  unfold Dmax
  field_simp
  nlinarith [sq_nonneg ((b:ℝ)-1)]

theorem grid_step {b q m i : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (hi : i ∈ Ico q m) :
    let d := gridSize b m
    ((b:ℝ)+1) * gridFactor b q *
      (f ((b:ℝ)*(((i:ℝ)+1)*d)^2) - f ((b:ℝ)*((i:ℝ)*d)^2))
      ≤ sweepCredit hb ((i:ℝ)*d) d := by
  obtain ⟨hqi,him⟩ := mem_Ico.mp hi
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hbp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqi' : (q:ℝ) ≤ i := by exact_mod_cast hqi
  have him' : (i:ℝ)+1 ≤ m := by exact_mod_cast him
  let d := gridSize b m
  have hd : 0 < d := by unfold d gridSize; positivity
  have hdim : (m:ℝ)*d = 1/((b:ℝ)+1) := by unfold d gridSize; field_simp
  have hi' : d < (i:ℝ)*d := by nlinarith
  have hdelta : (b:ℝ)*(((i:ℝ)+1)*d)^2-(b:ℝ)*((i:ℝ)*d)^2 =
      (b:ℝ)*(2*(i:ℝ)+1)*d^2 := by ring
  refine sweep_credit_lower hb hd hi' ?_ ?_ ?_
  · rw [← sub_pos, hdelta]
    positivity
  · refine le_trans ?_ (Dmax_le b)
    unfold Dmax
    rw [← hdim]
    gcongr
  · rw [hdelta, ← mul_assoc, show ((i:ℝ)*d-d)*d = ((i:ℝ)-1)*d^2 by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold gridFactor
    field_simp
    linarith

theorem grid_lower {b q m : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (hm : q ≤ m) :
    ((b:ℝ)+1) * gridFactor b q *
       (f (Dmax b) - f ((b:ℝ)*((q:ℝ)*gridSize b m)^2)) ≤ credit hb q m := by
  let F := fun i : ℕ => f ((b:ℝ)*((i:ℝ)*gridSize b m)^2)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hend : F m = f (Dmax b) := by
    unfold F Dmax gridSize
    rw [show (m:ℝ)*(1 / ((b:ℝ)+1) / (m:ℝ)) = 1 / ((b:ℝ)+1) by field_simp]
  rw [← hend]
  change ((b:ℝ)+1)*gridFactor b q * (F m - F q) ≤ _
  rw [← sum_Ico_sub F hm, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold F
  push_cast
  exact grid_step hb hq hi

def lowerApprox (b : ℕ) (t : ℝ) : ℝ :=
  ((b:ℝ)+1)* ((1-t)/((b:ℝ)*(2+t))) * (f (Dmax b) - f (Dmax b * t^2))

theorem approx_bound {b q : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) :
    lowerApprox b (q:ℝ)⁻¹ ≤ credit hb q (q^2) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hfac : (1-(q:ℝ)⁻¹) / ((b:ℝ)*(2+(q:ℝ)⁻¹)) = gridFactor b q := by
    unfold gridFactor
    field_simp
  have hd : Dmax b * ((q:ℝ)⁻¹)^2 = (b:ℝ)*((q:ℝ)*gridSize b (q^2))^2 := by
    unfold Dmax gridSize
    push_cast
    field_simp
  unfold lowerApprox
  rw [hfac, hd]
  exact grid_lower hb hq (by nlinarith)

theorem lowerApprox_continuous {b : ℕ} (hb : 2 ≤ b) :
    ContinuousAt (lowerApprox b) 0 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hf := f_continuous
  unfold lowerApprox
  fun_prop (disch := positivity)

theorem lowerApprox_limit {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun q : ℕ => lowerApprox b (q:ℝ)⁻¹) atTop (𝓝 (rate ((b:ℝ)+1))) := by
  have he : f (Dmax b) = bits (1/((b:ℝ)+1)) := by
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    have h := f_symmetric (r:=(b:ℝ)+1) (by linarith)
    simpa [Dmax] using h
  have hlim : lowerApprox b 0 = rate ((b:ℝ)+1) := by
    simp only [lowerApprox, he, zero_pow (by decide : 2 ≠ 0), mul_zero, f_zero,
      sub_zero, add_zero, rate, add_sub_cancel_right]
    ring
  rw [← hlim]
  exact (lowerApprox_continuous hb).tendsto.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop

/-- The full minimum-over-receivers schedule calculation, with no
regularity or coding assumptions on an abstract entropy function. -/
theorem eventually_above {b : ℕ} (hb : 2 ≤ b) (R : ℝ) (hr : R < rate ((b:ℝ)+1)) :
    ∀ᶠ q : ℕ in atTop, R < credit hb q (q^2) := by
  filter_upwards [(lowerApprox_limit hb).eventually_const_lt hr, eventually_ge_atTop 2]
    with q h hq
  exact lt_of_lt_of_le h (approx_bound hb hq)

theorem schedule_beats_svw :
    ∃ q : ℕ, 2 ≤ q ∧ svw < credit (by decide : 2 ≤ 2) q (q^2) := by
  have h : svw < rate ((2:ℝ)+1) := by norm_num; exact strict_improvement
  exact ((eventually_ge_atTop 2).and (eventually_above (b:=2) (by decide) svw h)).exists

end
end S7
