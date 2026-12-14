module

public import S7.Rates
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The binary entropy of a rank-two marginal as a function of its determinant.
A proof via convexity of the log odds avoids integrals at the singular endpoint. -/
@[expose] public section
namespace S7
open Real Set
noncomputable section

def smallRoot (D : ℝ) : ℝ := (1-√(1-4*D))/2
def f (D : ℝ) : ℝ := bits (smallRoot D)
def odds (t : ℝ) : ℝ := log (1+t) - log (1-t)

theorem root_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/4)) :
    smallRoot x ∈ Icc (0:ℝ) 2⁻¹ := by
  have sqle : √(1-4*x) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hx.1]⟩
  unfold smallRoot
  constructor <;> linarith [sqrt_nonneg (1-4*x)]

theorem f_mono : MonotoneOn f (Icc (0:ℝ) (1/4)) := by
  intro x hx y hy hxy
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  apply Real.binEntropy_strictMonoOn.monotoneOn (root_mem hx) (root_mem hy)
  unfold smallRoot
  linarith [Real.sqrt_le_sqrt (show 1-4*y ≤ 1-4*x by linarith)]

@[simp] theorem f_zero : f 0 = 0 := by simp [f, bits, smallRoot]

theorem f_continuous : Continuous f := by
  unfold f bits smallRoot
  fun_prop

theorem f_symmetric {r : ℝ} (hr : 2 ≤ r) :
    f ((r-1)*(1/r)^2) = bits (1/r) := by
  have hrp : 0 < r := by linarith
  have hp : 0 ≤ 1-2/r := by rw [sub_nonneg, div_le_iff₀ hrp]; linarith
  have hid : 1-4*((r-1)*(1/r)^2) = (1-2/r)^2 := by field_simp; ring
  unfold f smallRoot
  rw [hid, Real.sqrt_sq hp]
  congr 1
  ring

theorem odds_derivative {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivAt odds (2/(1-t^2)) t := by
  have h₁ : 0 < 1+t := by linarith [ht.1]
  have h₂ : 0 < 1-t := by linarith [ht.2]
  have h₃ : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
  have d := (((hasDerivAt_id' t).const_add 1).log h₁.ne').sub
    (((hasDerivAt_id' t).const_sub 1).log h₂.ne')
  convert d using 1
  · rfl
  field_simp
  ring

theorem odds_convex : ConvexOn ℝ (Ico 0 1) odds := by
  have dc : DifferentiableOn ℝ odds (Ico 0 1) :=
    fun _ hx => (odds_derivative hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) dc.continuousOn
    (dc.mono interior_subset)
  intro x hx y hy hxy
  have hX : x ∈ Ico (0:ℝ) 1 := interior_subset hx
  have hY : y ∈ Ico (0:ℝ) 1 := interior_subset hy
  rw [(odds_derivative hX).deriv, (odds_derivative hY).deriv]
  apply div_le_div_of_nonneg_left (by norm_num) (by nlinarith [hY.1, hY.2])
  nlinarith [hX.1]

theorem s_mem {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/4)) :
    √(1-4*x) ∈ Ioo (0:ℝ) 1 := by
  constructor
  · exact Real.sqrt_pos_of_pos (by linarith [hx.2])
  · rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    linarith [hx.1]

theorem f_derivative {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/4)) :
    HasDerivAt f (slope odds 0 (√(1-4*x)) / log 2) x := by
  have hs := s_mem hx
  have h₀ : 0 < 1-4*x := by linarith [hx.2]
  have e : HasDerivAt (fun x : ℝ => 1-4*x) (-4) x := by
    simpa using ((hasDerivAt_id' x).const_mul 4).const_sub 1
  have E : HasDerivAt smallRoot (1/√(1-4*x)) x := by
    convert ((e.sqrt h₀.ne').const_sub 1).div_const 2 using 1
    · rfl
    field_simp
    ring
  have hp : 0 < smallRoot x := by unfold smallRoot; linarith [hs.2]
  have hq : smallRoot x < 1 := by unfold smallRoot; linarith [hs.1]
  have B := (Real.hasDerivAt_binEntropy hp.ne' hq.ne).comp x E
  have hlog : log (1-smallRoot x) - log (smallRoot x) = odds (√(1-4*x)) := by
    unfold smallRoot odds
    rw [show 1 - (1-√(1-4*x))/2 = (1+√(1-4*x))/2 by ring,
        log_div (by linarith [hs.1]) (by norm_num),
        log_div (by linarith [hs.2]) (by norm_num)]
    ring
  convert B.div_const (log 2) using 1
  · rfl
  rw [hlog, slope_def_field, show odds 0 = 0 by simp [odds], sub_zero, sub_zero]
  ring

theorem f_concave : ConcaveOn ℝ (Icc (0:ℝ) (1/4)) f := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc 0 (1/4)) f_continuous.continuousOn
  · rw [interior_Icc]
    exact fun _ hx => (f_derivative hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(f_derivative hx).deriv, (f_derivative hy).deriv]
    apply div_le_div_of_nonneg_right _ log_two_pos.le
    apply odds_convex.slope_mono (show (0:ℝ) ∈ Ico 0 1 by simp)
    · exact ⟨⟨(s_mem hy).1.le,(s_mem hy).2⟩,(s_mem hy).1.ne'⟩
    · exact ⟨⟨(s_mem hx).1.le,(s_mem hx).2⟩,(s_mem hx).1.ne'⟩
    · apply Real.sqrt_le_sqrt; linarith

end
end S7
