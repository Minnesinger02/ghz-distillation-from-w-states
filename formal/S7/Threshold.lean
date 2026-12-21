module

public import S7.CellVariance

/-! One choice of constants for every sweep and every group, including
empty ones. The slack is for the elementary concentration bound. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def threshold (p n r : ℝ) (T l : ℕ) := 512*p*groupCharge n r T l

theorem threshold_bounds {p n r x y : ℝ} {T l N : ℕ} (H : Mesh r T l x y)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (ht : 0 < T) (hN : (N:ℝ) ≤ n/r) :
    let t := threshold p n r T l
    let a := p*log n
    0 < a ∧ a ≤ (p+1)*log n ∧ 0 < t ∧ 2*a*(7*meshLog r T l) ≤ t ∧
    4*a*(N*(32928*(log r)^2/(r^2*T))) ≤ t^2 ∧
    log 2 + (t+(p+1)*log n) ≤ 1024*p*groupCharge n r T l := by
  intro t a
  have hr : 0 < r := by linarith [H.hr]
  have hp' : 0 < p := by linarith
  have hn' : 0 < n := by linarith
  have hlu := H.logR
  have hln := half_log hn
  have hlr : 0 < log r := by linarith
  have hln' : 0 < log n := by linarith
  let L := meshLog r T l
  let B := log r*√(n*log n/(r^3*T))
  let G := groupCharge n r T l
  have hg : G = B + L*log n := rfl
  have hb : 0 ≤ B := by unfold B; positivity
  have hL : 1 ≤ L := H.one
  have hh : L*log n ≤ G := by rw [hg]; exact le_add_of_nonneg_left hb
  have hh' : log n ≤ G := le_trans (le_mul_of_one_le_left hln'.le hL) hh
  have hg' : 0 < G := hln'.trans_le hh'
  have hb' : B ≤ G := by rw [hg]; exact le_add_of_nonneg_right (by nlinarith)
  have he : t = 512*p*G := rfl
  have h1 : 0 < a := mul_pos hp' hln'
  have h2 : 0 < t := by rw [he]; positivity
  refine ⟨h1,by unfold a; linarith,h2,?_,?_,?_⟩
  · change 2*(p*log n)*(7*L) ≤ _
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hh hp'.le,mul_pos hp' hg']
  · have hb2 : B^2 = (log r)^2 * (n*log n/(r^3*T)) := by
      unfold B; rw [mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ 4*a*(n/r*(32928*(log r)^2/(r^2*T))) := by gcongr
      _ = 131712*p*B^2 := by rw [hb2]; unfold a; ring
      _ ≤ (512*p)^2 * G^2 := by
        exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ hb hb' _) (sq_nonneg _) (sq_nonneg _)
      _ = t^2 := by rw [he]; ring
  change _ ≤ 1024*p*G
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hh' hp'.le,le_mul_of_one_le_left hg'.le hp,
    hh',hln,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end S7
