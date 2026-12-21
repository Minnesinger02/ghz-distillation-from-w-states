module

public import S7.WFlags

/-! Evaluate the two local matrices on every computational component.
The flag supplies the common normalization. -/
@[expose] public section
namespace S7
open Finset Real Function InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i : ι}

def bare (s t : ℝ) : Qubit →L[ℂ] Qubit :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun k =>
      if k = 0 then x 0 + Complex.I * s * x 1 else (t:ℂ)*x 1
    map_add' x y := by ext k; fin_cases k <;> simp <;> ring
    map_smul' u x := by ext k; fin_cases k <;> simp <;> ring }

def weakOp (i : ι) (a c : ι → ℝ) (b : Bit) := bare (tilt i a c b) (stay i a c)

omit [DecidableEq ι] in
theorem weak_inner (h : WeakMove i a c) (x y : Qubit) :
    ∑ b, ⟪weakOp i a c b x,weakOp i a c b y⟫_ℂ = (2:ℂ)*⟪x,y⟫_ℂ := by
  have hs : (tilt i a c 0:ℂ)^2 + (stay i a c:ℂ)^2 = 1 := by
    exact_mod_cast (weak_scales h).1
  have hI := Complex.I_sq
  simp only [Bit,Fin.sum_univ_two,PiLp.inner_apply,RCLike.inner_apply,weakOp,tilt_zero]
  change (y 0+Complex.I*↑(tilt i a c 0)*y 1)*conj (x 0+Complex.I*↑(tilt i a c 0)*x 1) +
    (↑(stay i a c)*y 1)*conj (↑(stay i a c)*x 1) +
    ((y 0+Complex.I*↑(-tilt i a c 0)*y 1)*conj (x 0+Complex.I*↑(-tilt i a c 0)*x 1) +
    (↑(stay i a c)*y 1)*conj (↑(stay i a c)*x 1)) =
      2*(y 0*conj (x 0) + y 1*conj (x 1))
  simp only [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,map_neg]
  linear_combination (2*y 1*conj (x 1))*hs - (2*(↑(tilt i a c 0):ℂ)^2*y 1*conj (x 1))*hI

theorem weak_action (h : WeakMove i a c) (b : Bit) :
    atSite i (weakOp i a c b) (psi a) = branchKet i a c b := by
  ext z
  rw [atSite_apply]
  have h1 := w_site (↑(√(1-∑ j, a j))) a i (update z i 1) (update_self _ _ _)
  have hs : z i = 0 ∨ z i = 1 := (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) (z i)
  rcases hs with hs|hs
  · rw [hs]
    change psi a (update z i 0) + Complex.I*↑(tilt i a c b)*psi a (update z i 1) = _
    rw [show update z i 0 = z by rw [← hs,update_eq_self]]
    unfold psi branchKet
    rw [h1]
    by_cases he : z = 0
    · subst z
      have hh : update (0 : ι → Bit) i 1 = excited i := rfl
      rw [hh,ite_eq_left rfl,w_vac,w_vac]
      rfl
    have hh : update z i 1 ≠ excited i := by
      intro ha
      apply he
      funext j
      by_cases hj : j = i
      · subst j; exact hs
      have hv := congrFun ha j
      simpa [hj,excited] using hv
    rw [ite_eq_right hh,mul_zero,add_zero]
    simp only [wKet,PiLp.add_apply,PiLp.single_apply,ite_eq_right he,zero_add]
    have hc (d : ι → ℝ) :
        (∑ j, EuclideanSpace.single (excited j) (↑(√(d j)):ℂ)) z =
          ∑ j, (if z = excited j then (↑(√(d j)):ℂ) else 0) := by
      simp [Pi.single_apply]
    rw [hc,hc]
    exact sum_congr rfl fun j _ => by
      by_cases e : j = i
      · subst j
        have hz : z ≠ excited i := by intro he; simp [he,excited] at hs
        simp [hz]
      rw [h.fixed _ e]
  rw [hs]
  change (↑(stay i a c):ℂ)*psi a (update z i 1) = _
  unfold psi branchKet
  rw [h1,show update z i 1 = z by rw [← hs,update_eq_self],w_site _ _ i z hs]
  split
  · rw [← Complex.ofReal_mul,(weak_scales h).2]
  rw [mul_zero]

end
end S7
