module

public import S7.Variational
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate the variational principle on (0,1). Only pairs on
the actual support are used in logarithmic identities. -/
@[expose] public section
namespace S7
open Real Finset MeasureTheory InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {H G I J A B Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype Z]

def compatible (P : EigenData H I) (Q : EigenData H J) :=
  ∀ i j, P.p i*‖⟪Q.e j,P.e i⟫_ℂ‖^2 ≠ 0 → 0 < Q.p j

def relative (P : EigenData H I) (Q : EigenData H J) :=
  ∑ i, ∑ j, P.p i*‖⟪Q.e j,P.e i⟫_ℂ‖^2*(log (P.p i)-log (Q.p j))

def diffAtom (p q : ℝ) (u : ℂ) (t : ℝ) := p*‖u‖^2*((p-q)/denom p q t)

theorem diff_integral {p q : ℝ} (hp : 0 ≤ p) (u : ℂ) (hq : p*‖u‖^2 ≠ 0 → 0 < q) :
    IntervalIntegrable (diffAtom p q u) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, diffAtom p q u t) = p*‖u‖^2*(log p-log q) := by
  by_cases hz : p*‖u‖^2 = 0
  · have he : diffAtom p q u = fun _ => 0 := by funext t; simp [diffAtom,hz]
    simp [he,hz]
  have h1 := hq hz
  have h0 := hp.lt_of_ne fun h => hz (by rw [← h,zero_mul])
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) : denom p q t ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    apply ne_of_gt
    rcases ht.1.eq_or_lt with h|h
    · simp [denom,← h,h0]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp) (mul_pos h h1)
  have hc : ContinuousOn (diffAtom p q u) (Set.uIcc (0:ℝ) 1) :=
    continuousOn_const.mul (continuousOn_const.div
      (show Continuous (denom p q) by unfold denom; fun_prop).continuousOn hd)
  have hx (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => -(p*‖u‖^2)*log (denom p q t)) (diffAtom p q u t) t := by
    have H : HasDerivAt (denom p q) (q-p) t := by
      convert (((hasDerivAt_id' t).const_sub 1).mul_const p).add
        ((hasDerivAt_id' t).mul_const q) using 1
      · rfl
      ring
    convert (H.log (hd t ht)).const_mul (-(p*‖u‖^2)) using 1
    unfold diffAtom
    ring
  refine ⟨hc.intervalIntegrable,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hx hc.intervalIntegrable]
  simp [denom]; ring

def infoDensity (P : EigenData H I) (Q : EigenData H J) (t : ℝ) :=
  ∑ i, ∑ j, diffAtom (P.p i) (Q.p j) ⟪Q.e j,P.e i⟫_ℂ t

theorem relative_integral {P : EigenData H I} {Q : EigenData H J} (hc : compatible P Q) :
    IntervalIntegrable (infoDensity P Q) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, infoDensity P Q t) = relative P Q := by
  let f := fun i j => diffAtom (P.p i) (Q.p j) ⟪Q.e j,P.e i⟫_ℂ
  have h (i j) (_ : j ∈ univ) : IntervalIntegrable (f i j) volume 0 1 :=
    (diff_integral (P.nn i) _ (hc i j)).1
  have hi (i) (_ : i ∈ univ) :
      IntervalIntegrable (fun t => ∑ j, f i j t) volume 0 1 := by
    convert IntervalIntegrable.sum univ (h i) using 1
    funext t; rw [Finset.sum_apply]
  constructor
  · convert IntervalIntegrable.sum univ hi using 1
    funext t; rw [Finset.sum_apply]; rfl
  unfold infoDensity
  rw [intervalIntegral.integral_finsetSum hi]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (h i)]
  exact sum_congr rfl fun j _ => (diff_integral (P.nn i) _ (hc i j)).2

theorem resolvent_density (P : EigenData H I) (Q : EigenData H J)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    resolvent P Q t = obs P 1 + t*infoDensity P Q t := by
  have h (i j) : resolventAtom (P.p i) (Q.p j) t ⟪Q.e j,P.e i⟫_ℂ =
      P.p i*‖⟪Q.e j,P.e i⟫_ℂ‖^2+t*diffAtom (P.p i) (Q.p j) ⟪Q.e j,P.e i⟫_ℂ t := by
    rcases (P.nn i).eq_or_lt with h|h
    · simp [resolventAtom,diffAtom,← h]
    have hd : 0 < denom (P.p i) (Q.p j) t :=
      add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) h) (mul_nonneg ht.1.le (Q.nn j))
    unfold resolventAtom diffAtom
    field_simp
    unfold denom
    ring
  unfold resolvent infoDensity
  simp_rw [h,sum_add_distrib,← mul_sum,Q.e.sum_sq_norm_inner_right,
    P.e.orthonormal.norm_eq_one,one_pow,mul_one,obs_one]

theorem relative_dpi [CompleteSpace H] [CompleteSpace G] (D : Channel Z H G)
    {P : EigenData H I} {Q : EigenData H J} {U : EigenData G A} {V : EigenData G B}
    (hp : obs U = obs P ∘ pull D) (hq : obs V = obs Q ∘ pull D)
    (h : compatible P Q) (h' : compatible U V) :
    relative U V ≤ relative P Q := by
  obtain ⟨hi,he⟩ := relative_integral h
  obtain ⟨hi',he'⟩ := relative_integral h'
  rw [← he,← he']
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi' hi fun t ht => ?_
  have hh := resolvent_dpi D hp hq ht
  rw [resolvent_density _ _ ht,resolvent_density _ _ ht,hp,Function.comp_apply,pull_one] at hh
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hh) ht.1

end
end S7
