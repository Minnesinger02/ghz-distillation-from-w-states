module

public import S7.TensorKet

/-! A local operation on an arbitrary site of a finite register array.
The construction acts on amplitudes without a choice of qubit order. -/
@[expose] public section
namespace S7
open Finset Function ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D]

def fibre (i : ι) (x : Register (ι → D)) (z : ι → D) : Register D :=
  WithLp.toLp 2 fun a => x (update z i a)

def atSite (i : ι) (A : Register D →L[ℂ] Register D) :
    Register (ι → D) →L[ℂ] Register (ι → D) :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun z => A (fibre i x z) (z i))
    map_add' x y := by
      have ha z : fibre i (x+y) z = fibre i x z + fibre i y z := rfl
      ext z
      change A (fibre i (x+y) z) (z i) = _
      rw [ha,map_add]
      rfl
    map_smul' c x := by
      have hs z : fibre i (c • x) z = c • fibre i x z := rfl
      ext z
      change A (fibre i (c • x) z) (z i) = _
      rw [hs,map_smul]
      rfl }

theorem atSite_apply (i : ι) (A : Register D →L[ℂ] Register D) (x : Register (ι → D))
    (z : ι → D) : atSite i A x z = A (fibre i x z) (z i) := rfl

theorem fibre_at (i : ι) (A : Register D →L[ℂ] Register D) (x : Register (ι → D))
    (z : ι → D) : fibre i (atSite i A x) z = A (fibre i x z) := by
  have he a : fibre i x (update z i a) = fibre i x z := by
    ext b
    change x (update (update z i a) i b) = _
    rw [update_idem]
    rfl
  ext a
  change atSite i A x (update z i a) = _
  rw [atSite_apply,update_self,he]

def siteHom (i : ι) :
    (Register D →L[ℂ] Register D) →+* (Register (ι → D) →L[ℂ] Register (ι → D)) where
  toFun := atSite i
  map_one' := by
    ext x z
    change x (update z i (z i)) = x z
    rw [update_eq_self]
  map_zero' := by ext x z; rfl
  map_add' _ _ := by ext x z; rfl
  map_mul' A B := by
    ext x z
    change A (B (fibre i x z)) (z i) = A (fibre i (atSite i B x) z) (z i)
    rw [fibre_at]

variable [DecidableEq D]

theorem array_component (A : Register D →L[ℂ] Register D) (y : Register D) (d : D) :
    A y d = ∑ t, y t * A (EuclideanSpace.single t 1) d := by
  have he := congrArg (fun z => A z d) ((EuclideanSpace.basisFun D ℂ).sum_repr y)
  simpa [map_sum,EuclideanSpace.basisFun_apply] using he.symm

theorem site_commute {i j : ι} (h : i ≠ j) (A B : Register D →L[ℂ] Register D) :
    Commute (atSite i A) (atSite j B) := by
  have ha (k : ι) (T : Register D →L[ℂ] Register D) (x : Register (ι → D)) (z : ι → D) :
      atSite k T x z = ∑ t, x (update z k t)*T (EuclideanSpace.single t 1) (z k) :=
    array_component T _ _
  change atSite i A * atSite j B = atSite j B * atSite i A
  ext x z
  change atSite i A (atSite j B x) z = atSite j B (atSite i A x) z
  simp only [ha,update_of_ne h,update_of_ne h.symm,sum_mul,update_comm h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

end
end S7
