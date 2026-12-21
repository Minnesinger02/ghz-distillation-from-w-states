module

public import S7.Channel

/-! Resolvent variational principle for the data processing step in
(31). The input and output need not commute or be invertible. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] [Fintype J]

structure EigenData (H I : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I] where
  e : OrthonormalBasis I ℂ H
  p : I → ℝ
  nn : ∀ i, 0 ≤ p i

def obs (P : EigenData H I) : QState H := fun T => ∑ i, P.p i * vectorState (P.e i) T

theorem obs_one (P : EigenData H I) : obs P 1 = ∑ i, P.p i := by
  simp [obs,vector_one,P.e.orthonormal.norm_eq_one]

def denom (p q t : ℝ) := (1-t)*p+t*q

def quadraticAtom (p q t : ℝ) (u z : ℂ) :=
  2*p*(conj z*u).re-denom p q t*‖z‖^2

def resolventAtom (p q t : ℝ) (u : ℂ) := p^2/denom p q t * ‖u‖^2

theorem resolvent_square {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) (u z : ℂ) :
    resolventAtom p q t u - quadraticAtom p q t u z =
      denom p q t * ‖z-(↑(p/denom p q t):ℂ)*u‖^2 := by
  let a := denom p q t
  by_cases ha : a = 0
  · have he : p = 0 := by
      apply le_antisymm _ hp
      apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr ht.2)
      change (1-t)*p ≤ 0
      unfold a denom at ha
      linarith [mul_nonneg ht.1.le hq]
    unfold resolventAtom quadraticAtom
    simp [he]
  change p^2/a*‖u‖^2 - (2*p*(conj z*u).re-a*‖z‖^2) =
    a*‖z-(↑(p/a):ℂ)*u‖^2
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

variable [CompleteSpace H]

def quadratic (P : EigenData H I) (Q : EigenData H J) (t : ℝ) (T : H →L[ℂ] H) :=
  2*obs P T-(1-t)*obs P (star T*T)-t*obs Q (T*star T)

omit [CompleteSpace H] in
def resolvent (P : EigenData H I) (Q : EigenData H J) (t : ℝ) :=
  ∑ i, ∑ j, resolventAtom (P.p i) (Q.p j) t ⟪Q.e j,P.e i⟫_ℂ

theorem quadratic_expand (P : EigenData H I) (Q : EigenData H J) (t : ℝ) (T : H →L[ℂ] H) :
    quadratic P Q t T =
      ∑ i, ∑ j, quadraticAtom (P.p i) (Q.p j) t ⟪Q.e j,P.e i⟫_ℂ ⟪Q.e j,T (P.e i)⟫_ℂ := by
  have h1 (i) : vectorState (P.e i) T =
      ∑ j, (conj ⟪Q.e j,T (P.e i)⟫_ℂ*⟪Q.e j,P.e i⟫_ℂ).re := by
    rw [← Complex.re_sum]
    simp only [inner_conj_symm,Q.e.sum_inner_mul_inner]; rfl
  have h2 (i) : vectorState (P.e i) (star T*T) =
      ∑ j, ‖⟪Q.e j,T (P.e i)⟫_ℂ‖^2 := by rw [vector_norm,Q.e.sum_sq_norm_inner_right]
  have h3 (j) : vectorState (Q.e j) (T*star T) =
      ∑ i, ‖⟪Q.e j,T (P.e i)⟫_ℂ‖^2 := by
    have h := vector_norm (Q.e j) (star T)
    rw [star_star,← P.e.sum_sq_norm_inner_right,star_eq_adjoint] at h
    rw [star_eq_adjoint,h]
    simp_rw [adjoint_inner_right,norm_inner_symm (Q.e j)]
  unfold quadratic obs
  simp_rw [h1,h2,h3,mul_sum]
  rw [sum_comm (f:=fun j i => t*(Q.p j*‖⟪Q.e j,T (P.e i)⟫_ℂ‖^2)),← sum_sub_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold quadraticAtom denom
  ring

end
end S7
