module

public import S7.Coefficients

/-! Algebraic part of the two-variable Hessian test in Section 7.3.
The scalar inequality (35) is explicit in the hypotheses below. -/
@[expose] public section
namespace S7
noncomputable section

theorem psd_from_determinant {a b c : ℝ} (ha : 0 < a) (hdet : 0 ≤ a*c-b^2)
    (u v : ℝ) : 0 ≤ a*u^2-2*b*u*v+c*v^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  calc
    0 ≤ (a*u-b*v)^2+(a*c-b^2)*v^2 := by positivity
    _ = _ := by ring

/-- The off-diagonal Hessian determinant in the transformed variables.
D and E are the two arguments of w, and F=h-2Dg. -/
theorem hessian_determinant {X y z D E hD hE gD gE FD FE : ℝ}
    (h₁ : D = (y+z)*X^2) (h₂ : E = (1+z)*y*X^2)
    (h₃ : FD = hD-2*D*gD) (h₄ : FE = hE-2*E*gE) :
    let B := (1+z)*gE-gD
    let C := 2*z*X^2*gD+(hE-hD)
    X^2*B*(2*z*FD+2*y*C)-C^2 =
    2*z*X^2*((1+z)*gE*FD-gD*FE)-(hE-hD)*(FE-FD) := by
  subst FD FE D E
  dsimp only
  ring

/-- Hessian nonnegativity on 0<A<X with y=A/X and z>0. The inequality
applies to arbitrary variations p and q in the original coordinates. -/
theorem hessian_psd {X y z D E hD hE gD gE FD FE : ℝ}
    (hx : 0 < X) (hz : 0 < z) (hy : 0 < y) (hy' : y < 1)
    (h₁ : D = (y+z)*X^2) (h₂ : E = (1+z)*y*X^2)
    (h₃ : FD = hD-2*D*gD) (h₄ : FE = hE-2*E*gE)
    (hh : hD ≤ hE) (hg : gD ≤ gE) (hge : 0 < gE)
    (hF : FD ≤ FE) (hf : 0 < FD)
    (hs : (hE-hD)*(FE-FD) ≤ 2*(D-E)*(gE*FD-gD*FE))
    (p q : ℝ) :
    0 ≤ X^2*((1+z)*gE*(p+y*q)^2-gD*(p+(y+2*z)*q)^2)
        - 2*(hE-hD)*p*q + 2*z*hD*q^2 := by
  let B := (1+z)*gE-gD
  let C := 2*z*X^2*gD+(hE-hD)
  have eq : D-E = z*X^2*(1-y) := by rw [h₁,h₂]; ring
  have hp : 0 < 2*(D-E) := by rw [eq]; have := sub_pos.mpr hy'; positivity
  have hp' : 2*(D-E) ≤ 2*z*X^2 := by
    rw [eq]; nlinarith [show 0 ≤ z*X^2*y by positivity]
  have hb : 0 < B := by unfold B; nlinarith
  have hs₁ : 0 ≤ gE*FD-gD*FE :=
    nonneg_of_mul_nonneg_right
      (le_trans (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hF)) hs) hp
  have hs₂ : gE*FD-gD*FE ≤ (1+z)*gE*FD-gD*FE := by
    nlinarith [show 0 ≤ z*gE*FD by positivity]
  have det : 0 ≤ X^2*B*(2*z*FD+2*y*C)-C^2 := by
    rw [hessian_determinant (gD:=gD) (gE:=gE) h₁ h₂ h₃ h₄]
    exact sub_nonneg.mpr (le_trans hs (mul_le_mul hp' hs₂ hs₁ (by positivity)))
  convert psd_from_determinant (by positivity) det (p+y*q) q using 1
  unfold B C
  rw [h₃, h₁]
  ring

end
end S7
