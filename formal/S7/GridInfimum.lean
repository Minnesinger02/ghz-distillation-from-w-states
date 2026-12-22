module

public import S7.GridLoss
public import S7.Refinement

/-! Lemma 5 in bits, with explicit two-sided bounds for the infimum over
all strict grids. The upper bound is witnessed by the quadratic grid. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000


def gridLosses (b T : ℕ) : Set ℝ :=
  {v | ∃ X : ℕ → ℝ, X 0 = 0 ∧ X T = 1/((b:ℝ)+1) ∧
    (∀ k ∈ range T, 0 ≤ X k ∧ X k < X (k+1) ∧ ((b:ℝ)+1)*X (k+1) ≤ 1) ∧
    v = gridLoss b T X / log 2}

theorem sweep_bounds_bits {b : ℕ} (hb : 2 ≤ b) {x y : ℝ}
    (hy : 0 ≤ y) (h : y < x) (hx : ((b:ℝ)+1)*x ≤ 1) :
    ((b:ℝ)+1)*(x-y)^3/(48*x*log 2) ≤ sweepLoss b x y/log 2 ∧
      sweepLoss b x y/log 2 ≤ 4*((b:ℝ)+1)*(x-y)^3/(x*log 2) := by
  obtain ⟨hl,hu⟩ := sweep_loss hb hy h hx
  simp only [div_mul_eq_div_div _ _ (log 2)]
  exact ⟨div_le_div_of_nonneg_right hl log_two_pos.le,
    div_le_div_of_nonneg_right hu log_two_pos.le⟩

theorem grid_infimum {b T : ℕ} (hb : 2 ≤ b) (hT : 0 < T) :
    (gridLosses b T).Nonempty ∧
    1/(48*((b:ℝ)+1)*T^2*log 2) ≤ sInf (gridLosses b T) ∧
    sInf (gridLosses b T) ≤ 32/(((b:ℝ)+1)*T^2*log 2) := by
  let r := (b:ℝ)+1
  let X := fun k : ℕ => quadLevel r T k
  have hp : 0 < r := by unfold r; positivity
  have ht : 0 < (T:ℝ) := by positivity
  have hx (k) (hk : k ∈ range T) : 0 ≤ X k ∧ X k < X (k+1) ∧ r*X (k+1) ≤ 1 := by
    have hk' : (k:ℝ)+1 ≤ T := by exact_mod_cast mem_range.mp hk
    unfold X quadLevel
    push_cast
    refine ⟨by positivity,?_,?_⟩
    · gcongr; linarith
    rw [mul_div_cancel₀ _ hp.ne']
    exact pow_le_one₀ (by positivity) ((div_le_one ht).mpr hk')
  obtain ⟨h₁,h₂,h₃⟩ := grid_loss_upper hb hT
  have hm : gridLoss b T X / log 2 ∈ gridLosses b T := ⟨X,h₁,h₂,hx,rfl⟩
  have hl : 1/(48*r*T^2*log 2) ∈ lowerBounds (gridLosses b T) := by
    rintro v ⟨Y,h₀,he,hy,rfl⟩
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (grid_loss_lower hb hT Y h₀ he hy) log_two_pos.le
  refine ⟨⟨_,hm⟩,le_csInf ⟨_,hm⟩ hl,(csInf_le ⟨_,hl⟩ hm).trans ?_⟩
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right h₃ log_two_pos.le

end
end S7
