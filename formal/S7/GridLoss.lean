module

public import S7.Sweep
public import S7.SymmetricGrid

/-! Matching orders on the whole grid, with explicit constants in nats. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

def gridLoss (b T : ℕ) (X : ℕ → ℝ) :=
  ∑ k ∈ range T, sweepLoss b (X (k+1)) (X k)

theorem grid_identity {b T : ℕ} (X : ℕ → ℝ) (h0 : X 0 = 0) :
    gridLoss b T X = equalValue b (X T)*log 2 -
      ∑ k ∈ range T, balanced b (X (k+1)) (X k) := by
  let F := fun k : ℕ => f (b*(X k)^2)
  have he : ∑ k ∈ range T, (F (k+1)-F k) = F T := by
    rw [sum_range_sub]; simp [F,h0]
  unfold gridLoss sweepLoss entropyDiff equalValue
  rw [sum_sub_distrib,← mul_sum,← sum_mul,he]
  unfold F; ring

theorem cube_tangent {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    3*a^2*d-2*a^3 ≤ d^3 := by
  linarith only [mul_nonneg (sq_nonneg (d-a)) (by linarith : 0 ≤ d+2*a)]

theorem grid_loss_lower {b T : ℕ} (hb : 2 ≤ b) (hT : 0 < T) (X : ℕ → ℝ)
    (h0 : X 0 = 0) (he : X T = 1/((b:ℝ)+1))
    (hx : ∀ k ∈ range T, 0 ≤ X k ∧ X k < X (k+1) ∧ ((b:ℝ)+1)*X (k+1) ≤ 1) :
    1/(48*((b:ℝ)+1)*T^2) ≤ gridLoss b T X := by
  let r := (b:ℝ)+1
  let m := 1/r/(T:ℝ)
  have hp : 0 < r := by unfold r; positivity
  have ht : 0 < (T:ℝ) := by positivity
  have hm : 0 < m := by unfold m; positivity
  have h (k) (hk : k ∈ range T) :
      r^2/48 * (3*m^2*(X (k+1)-X k)-2*m^3) ≤ sweepLoss b (X (k+1)) (X k) := by
    obtain ⟨h1,h2,h3⟩ := hx k hk
    have hh := (sweep_loss hb h1 h2 h3).1
    have hu := h1.trans_lt h2
    refine le_trans (mul_le_mul_of_nonneg_left (cube_tangent
      (sub_nonneg.mpr h2.le) hm.le) (by positivity)) (le_trans ?_ hh)
    rw [le_div_iff₀ (by positivity)]
    change _ ≤ r * (X (k+1)-X k)^3
    have hd := sub_pos.mpr h2
    have he' : r*X (k+1) ≤ 1 := h3
    linarith only [mul_le_mul_of_nonneg_right he'
      (by positivity : 0 ≤ r*(X (k+1)-X k)^3)]
  refine le_trans ?_ (sum_le_sum h)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_range_sub,h0,sub_zero,he,
    sum_const,card_range,nsmul_eq_mul]
  change 1/(48*r*T^2) ≤ r^2/48 * (3*m^2*(1/r)-(T:ℝ)*(2*m^3))
  unfold m
  field_simp
  norm_num

theorem grid_loss_upper {b T : ℕ} (hb : 2 ≤ b) (hT : 0 < T) :
    let r := (b:ℝ)+1
    let X := fun k : ℕ => quadLevel r T k
    X 0 = 0 ∧ X T = 1/r ∧ gridLoss b T X ≤ 32/(r*T^2) := by
  intro r X
  have hp : 0 < r := by unfold r; positivity
  have ht : 0 < (T:ℝ) := by positivity
  refine ⟨by simp [X,quadLevel],by simp [X,quadLevel,ht.ne'],?_⟩
  have hx (k) (hk : k ∈ range T) : 0 ≤ X k ∧ X k < X (k+1) ∧ r*X (k+1) ≤ 1 := by
    have hk' : (k:ℝ)+1 ≤ T := by exact_mod_cast mem_range.mp hk
    unfold X quadLevel
    push_cast
    refine ⟨by positivity,?_,?_⟩
    · gcongr; linarith
    rw [mul_div_cancel₀ _ hp.ne']
    exact pow_le_one₀ (by positivity) ((div_le_one ht).mpr hk')
  have hh (k) (hk : k ∈ range T) :
      sweepLoss b (X (k+1)) (X k) ≤ 4*r*((X (k+1)-X k)^3/X (k+1)) := by
    obtain ⟨h1,h2,h3⟩ := hx k hk
    rw [← mul_div_assoc]
    exact (sweep_loss hb h1 h2 h3).2
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have q := quadratic_grid (T:=T) hp hT
  unfold X
  simp only [Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left q (show 0 ≤ 4*r by positivity)).trans_eq ?_
  field_simp
  norm_num

end
end S7
