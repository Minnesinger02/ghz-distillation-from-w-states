module

public import S7.PhaseState

/-! The specified triangular instrument sends the entire input ket to
the unnormalized child ket. This includes outcomes of zero probability. -/
@[expose] public section
namespace S7
open Finset Real Function
noncomputable section
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    (K : QR X) (i : ι) (s : PhaseState ι) (x : X)

theorem branch_factor (j : ι) :
    let d := if j = i then K.C x else K.A x
    (↑(√(outProb K i s x)):ℂ)*↑(√((advance K i s x).a j)) = d * ↑(√(s.a j)) := by
  intro d
  let q := outProb K i s x
  let a := (advance K i s x).a j
  have ha := (advance K i s x).valid.nn j (mem_univ j)
  have hb := s.valid.nn j (mem_univ j)
  have hc : d = ↑‖d‖ := by unfold d; split; exact K.diag₁ x; exact K.diag₀ x
  have hh : (√q*√a)^2 = (‖d‖*√(s.a j))^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (outProb_nn K i s x),sq_sqrt ha,sq_sqrt hb,
      ← Complex.normSq_eq_norm_sq]
    have he : q*a = q*child (aligned K s) univ i s.a x j := rfl
    rw [he]
    have hal : alpha (aligned K s) x = Complex.normSq (K.A x) := by
      simp [alpha,aligned,Complex.normSq_eq_norm_sq,phasor_unit]
    have h0 := outProb_nn K i s x
    have h1 : 0 ≤ s.a i * gamma (aligned K s) x :=
      mul_nonneg (s.valid.nn i (mem_univ _)) (Complex.normSq_nonneg _)
    have h2 : 0 ≤ ∑ t ∈ univ.erase i, s.a t :=
      sum_nonneg fun t _ => s.valid.nn t (mem_univ _)
    have h3 : 0 ≤ alpha (aligned K s) x := Complex.normSq_nonneg _
    have h4 : 0 ≤ vacuumMass (aligned K s) univ i s.a x := Complex.normSq_nonneg _
    have heq : q = vacuumMass (aligned K s) univ i s.a x +
        (s.a i*gamma (aligned K s) x+(∑ t ∈ univ.erase i,s.a t)*alpha (aligned K s) x) := rfl
    have hq : q*a = q*(‖d‖^2*s.a j/q) := by
      unfold a d
      simp only [advance,nextWeights,child,← Complex.normSq_eq_norm_sq]
      split
      · next e => subst j; rw [mul_comm (s.a i)]; rfl
      rw [div_mul_eq_mul_div,hal]; rfl
    rw [← he,hq]
    rcases (show 0 ≤ q from h0).eq_or_lt with h|h
    · rw [← h,zero_mul]
      unfold d
      split
      · next e =>
          subst j
          change 0 = gamma (aligned K s) x * s.a i
          linarith [mul_nonneg h2 h3]
      next e =>
        rw [← hal]
        have hm : s.a j ≤ ∑ t ∈ univ.erase i, s.a t :=
          single_le_sum (fun t _ => s.valid.nn t (mem_univ _)) (mem_erase.mpr ⟨e,mem_univ _⟩)
        linarith [mul_le_mul_of_nonneg_right hm h3,mul_nonneg hb h3]
    rw [mul_div_cancel₀ _ h.ne',Complex.normSq_eq_norm_sq]
  have he := (sq_eq_sq₀ (by positivity) (by positivity)).mp hh
  rw [hc,← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal he

theorem branch_action :
    atSite i (triangular K.toTri x) (phaseKet s) =
      (↑(√(outProb K i s x)):ℂ) • phaseKet (advance K i s x) := by
  ext z
  rw [atSite_apply,PiLp.smul_apply,smul_eq_mul]
  have h1 := w_site s.z s.a i (update z i 1) (update_self _ _ _)
  have hs : z i = 0 ∨ z i = 1 := (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) _
  unfold phaseKet
  rcases hs with hs|hs
  · rw [hs]
    change K.A x * wKet s.z s.a (update z i 0) + K.B x*wKet s.z s.a (update z i 1) = _
    rw [show update z i 0 = z by rw [← hs,update_eq_self],h1]
    by_cases he : z = 0
    · subst z
      rw [show update (0 : ι → Bit) i 1 = excited i from rfl,ite_eq_left rfl,
        w_vac,w_vac,vacuum_update,aligned_vac]
    have hh : update z i 1 ≠ excited i := by
      intro ha
      apply he
      funext j
      by_cases hj : j = i
      · subst j; exact hs
      have hv := congrFun ha j
      simpa [hj,excited] using hv
    rw [ite_eq_right hh,mul_zero,add_zero]
    by_cases e : ∃ j, z = excited j
    · obtain ⟨j,rfl⟩ := e
      have hj : j ≠ i := by rintro rfl; simp [excited] at hs
      rw [w_exc,w_exc,branch_factor,ite_eq_right hj]
    push Not at e
    simp [wKet,e,he]
  rw [hs]
  change K.C x * wKet s.z s.a (update z i 1) = _
  rw [h1,show update z i 1 = z by rw [← hs,update_eq_self],w_site _ _ i z hs]
  split
  · rw [branch_factor,ite_eq_left rfl]
  simp

end
end S7
