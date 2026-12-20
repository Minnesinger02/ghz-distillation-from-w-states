module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.NoncommRing

/-! Hayashi–Nagaoka in an ordered C*-algebra. Write R = √H. The
normalization R E R = S handles the kernel without an inverse there. -/
@[expose] public section
namespace S7
open Finset CFC
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem hn_split {B R : A} (hb : 0 ≤ B) (hb' : B ≤ 1) (hr : IsSelfAdjoint R) :
    B ≤ (R * B * R + R * B * R) + ((1-R)*(1-R) + (1-R)*(1-R)) := by
  have h := ((hr.add hr).sub (IsSelfAdjoint.one A)).conjugate_nonneg hb
  have h' := ((IsSelfAdjoint.one A).sub hr).conjugate_le_conjugate hb'
  rw [mul_one] at h'
  refine le_trans ?_ (add_le_add (le_refl _) (add_le_add h' h'))
  rw [← sub_nonneg]
  convert h using 1
  noncomm_ring

theorem hayashi_nagaoka {S H E : A} (hs : 0 ≤ S) (hs' : S ≤ 1) (hh : S ≤ H)
    (he : 0 ≤ E) (he' : E ≤ 1) (hn : sqrt H * E * sqrt H = S) :
    1-E ≤ 2*(1-S)+4*(H-S) := by
  let R := sqrt H
  have hr : IsSelfAdjoint R := .of_nonneg (sqrt_nonneg H)
  have hsq : R*R = H := sqrt_mul_sqrt_self _ (hs.trans hh)
  have heq : R*(1-E)*R = H-S := by rw [mul_sub,mul_one,sub_mul,hsq]; exact congrArg _ hn
  have hsr : S ≤ R := (CStarAlgebra.self_le_sqrt_of_nonneg_of_norm_le_one hs
    ((CStarAlgebra.norm_le_one_iff_of_nonneg S hs).mpr hs')).trans (sqrt_le_sqrt _ _ hh)
  have hR : (1-R)*(1-R) ≤ (1-S)+(H-S) := by
    calc
      _ = (1-R)+(H-R) := by rw [← hsq]; noncomm_ring
      _ ≤ _ := add_le_add (sub_le_sub_left hsr _) (sub_le_sub_left hsr _)
  refine (hn_split (sub_nonneg.mpr he') (sub_le_self 1 he) hr).trans ?_
  rw [heq]
  refine (add_le_add (le_refl _) (add_le_add hR hR)).trans_eq ?_
  noncomm_ring

omit [PartialOrder A] [StarOrderedRing A] in
theorem support_inverse (R : A) (hr : IsSelfAdjoint R) (hf : (spectrum ℝ R).Finite) :
    ∃ V : A, IsSelfAdjoint V ∧ R*V = V*R ∧ R*V*R = R := by
  let f := fun x : ℝ => x⁻¹
  have hc := hf.continuousOn f
  have h0 := hf.continuousOn (id : ℝ → ℝ)
  have h1 := hf.continuousOn (fun x : ℝ => id x * f x)
  have hid := cfc_id ℝ R hr
  refine ⟨cfc f R,cfc_predicate f R,?_,?_⟩
  · calc
      _ = cfc (fun x => id x * f x) R := by rw [cfc_mul _ _ R h0 hc,hid]
      _ = cfc (fun x => f x * id x) R := cfc_congr fun _ _ => mul_comm _ _
      _ = _ := by rw [cfc_mul _ _ R hc h0,hid]
  calc
    _ = cfc (fun x => id x * f x * id x) R := by
      rw [cfc_mul (fun x => id x * f x) id R h1 h0,cfc_mul _ _ R h0 hc,hid]
    _ = cfc id R := cfc_congr fun x _ => by
      change x * x⁻¹ * x = x
      by_cases h : x = 0 <;> simp [h]
    _ = R := hid

theorem compress_test {R P S : A} (hp : IsSelfAdjoint P) (hr : R*P = R)
    (hs : 0 ≤ S) (hle : S ≤ R*R) : P*S*P = S := by
  have hq := (IsSelfAdjoint.one A).sub hp
  have he : R*(1-P)=0 := by rw [mul_sub,mul_one,hr,sub_self]
  have hz := hq.conjugate_le_conjugate hle
  rw [mul_assoc (1-P) (R*R),mul_assoc R,he,mul_zero,mul_zero] at hz
  have hx : sqrt S*(1-P) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,hq.star_eq,(IsSelfAdjoint.of_nonneg (sqrt_nonneg S)).star_eq,
      mul_assoc,← mul_assoc (sqrt S),sqrt_mul_sqrt_self S hs,← mul_assoc]
    exact hz.antisymm (hq.conjugate_nonneg hs)
  rw [mul_sub,mul_one,sub_eq_zero] at hx
  have hx' := congrArg star hx
  simp only [star_mul,hp.star_eq,(IsSelfAdjoint.of_nonneg (sqrt_nonneg S)).star_eq] at hx'
  calc
    _ = P*(sqrt S * sqrt S)*P := by rw [sqrt_mul_sqrt_self S hs]
    _ = S := by rw [← mul_assoc,← hx',mul_assoc,← hx,sqrt_mul_sqrt_self S hs]

end
end S7
