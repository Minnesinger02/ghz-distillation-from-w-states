module

public import S7.LengthFromGroups

/-! Uniform estimates at a single cell of the decreasing mesh.
The zero end point is allowed. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def meshLog (r : ℝ) (T l : ℕ) := 1+log r+2*log ((T:ℝ)/((l:ℝ)+1))

structure Mesh (r : ℝ) (T l : ℕ) (x y : ℝ) : Prop where
  hr : 3 ≤ r
  logR : 1/2 ≤ log r
  pos : 0 < x
  norm : r*x ≤ 1
  nn : 0 ≤ y
  lt : y < x
  small : y = 0 ∨ x/4 ≤ y
  one : 1 ≤ meshLog r T l
  scale : 1-log x = meshLog r T l
  first : x*(x-y)*meshLog r T l ≤ 14*log r/(r^2*T)
  second : x*(x-y)*meshLog r T l^2 ≤ 98*(log r)^2/(r^2*T)

theorem half_log {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ log x := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]

theorem quadratic_cell {r : ℝ} {l T : ℕ} (hr : 3 ≤ r) (hl : l ∈ range T) :
    Mesh r T l (quadLevel r T (↑(l+1:ℕ))) (quadLevel r T l) := by
  have hlt := mem_range.mp hl
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hp : 0 < r := by linarith
  have hg := half_log (show 2 ≤ r by linarith)
  let u := ((l:ℝ)+1)/T
  let v := (l:ℝ)/T
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hh : u ≤ 1 := (div_le_one ht).mpr (by exact_mod_cast hlt)
  have hlv : v < u := by unfold v u; exact div_lt_div_of_pos_right (by linarith) ht
  have hd : u^2/r - v^2/r ≤ 2*u/(r*T) := by
    unfold u v
    field_simp
    linarith
  have he : 1-log (u^2/r) = meshLog r T l := by
    rw [log_div (by positivity) hp.ne',log_pow,meshLog,
      log_div ht.ne' (by positivity)]
    unfold u
    rw [log_div (by positivity) ht.ne']
    push_cast
    ring
  have hw := grid_weight hu hh hg hp ht rfl hd
  rw [show 1/u = (T:ℝ)/((l:ℝ)+1) by unfold u; rw [one_div,inv_div]] at hw
  simp only [quadLevel,Nat.cast_add,Nat.cast_one]
  change Mesh r T l (u^2/r) (v^2/r)
  refine ⟨hr,hg,by positivity,?_,by positivity,?_,?_,?_,he,hw.1,hw.2⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    nlinarith
  · exact div_lt_div_of_pos_right (by nlinarith) hp
  · by_cases hz : l = 0
    · left; simp [v,hz]
    have hc : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
    right
    unfold u v
    field_simp
    nlinarith
  rw [← he]
  have hs : u^2/r ≤ 1 := (div_le_one hp).mpr (by nlinarith)
  linarith [log_nonpos (by positivity) hs]

end
end S7
