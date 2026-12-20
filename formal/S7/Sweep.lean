module

public import S7.SweepBounds
public import S7.Shortfall

/-! The balanced sweep and its total chord deficit. All displayed
quantities in this module use nats. The grid order is reversed. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem mesh_sums (b : ℕ) :
    (∑ k ∈ range (b+1), (k:ℝ)) = b*((b:ℝ)+1)/2 ∧
    (∑ k ∈ range (b+1), (k:ℝ)^2) = b*((b:ℝ)+1)*(2*(b:ℝ)+1)/6 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun k : ℕ => (k:ℝ)^2),ih.1,ih.2]
    push_cast
    constructor <;> ring

def point (b k : ℕ) := (k:ℝ)/b

theorem mesh_average {b : ℕ} (hb : 2 ≤ b) :
    (∑ k ∈ range (b+1), point b k) = ((b:ℝ)+1)/2 ∧
    ((b:ℝ)+1)/12 ≤ ∑ k ∈ range (b+1), point b k * (1-point b k) := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  unfold point
  constructor
  · rw [← sum_div,(mesh_sums b).1]; field_simp
  simp_rw [mul_sub,mul_one,← sq,div_pow,sum_sub_distrib,← sum_div]
  rw [(mesh_sums b).1,(mesh_sums b).2]
  field_simp
  nlinarith

def entropyDiff (b : ℕ) (x y : ℝ) :=
  (f (b*x^2)-f (b*y^2))*log 2

def balanced (b : ℕ) (x y : ℝ) :=
  (((b:ℝ)+1)*entropyDiff b x y - ∑ k ∈ range (b+1),
    phi x y ((b:ℝ)*y+(k:ℝ)*(x-y)))/b

def sweepLoss (b : ℕ) (x y : ℝ) :=
  ((b:ℝ)+1)/(2*b)*entropyDiff b x y-balanced b x y

theorem sweep_deficit {b : ℕ} (hb : 2 ≤ b) (x y : ℝ) :
    (b:ℝ)*sweepLoss b x y =
      ∑ k ∈ range (b+1), gap (phi x y) (b*y) (b*x) (point b k) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he : phi x y (b*y)+phi x y (b*x) = entropyDiff b x y := by
    unfold phi entropyDiff
    rw [show x*(b*y)=y*(b*x) by ring,show x*(b*x)=b*x^2 by ring,show y*(b*y)=b*y^2 by ring]
    ring
  have hz (k : ℕ) : (1-point b k)*(b*y)+point b k*(b*x) = (b:ℝ)*y+k*(x-y) := by
    unfold point; field_simp; ring
  simp only [gap,hz,sum_sub_distrib,sum_add_distrib,← sum_mul,sum_const,card_range,
    nsmul_eq_mul,(mesh_average hb).1]
  unfold sweepLoss balanced
  rw [← he]
  push_cast
  field_simp
  ring_nf

theorem sweep_loss {b : ℕ} (hb : 2 ≤ b) {x y : ℝ} (hy : 0 ≤ y) (h : y < x)
    (hu : ((b:ℝ)+1)*x ≤ 1) :
    ((b:ℝ)+1)*(x-y)^3/(48*x) ≤ sweepLoss b x y ∧
    sweepLoss b x y ≤ 4*((b:ℝ)+1)*(x-y)^3/x := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hx := hy.trans_lt h
  have hd := sub_pos.mpr h
  have hv := det_feasible hx.le (mul_pos hp hx).le (by linarith)
  have hh (k) (hk : k ∈ range (b+1)) := chord_estimate hy h hp hv
    (show point b k ∈ Set.Icc (0:ℝ) 1 from
      ⟨by unfold point; positivity,(div_le_one hp).mpr (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk)))⟩)
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [sweep_deficit hb]
    refine le_trans ?_ (sum_le_sum (fun k hk => (hh k hk).1))
    simp_rw [mul_assoc (_/_) (point b _),← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mesh_average hb).2 (by positivity))
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ hp
  rw [sweep_deficit hb]
  refine (sum_le_sum (fun k hk => (hh k hk).2)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

end
end S7
