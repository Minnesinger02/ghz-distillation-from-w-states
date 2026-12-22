module

public import S7.MixedUnitary

/-! Product structure of arbitrary local unitary corrections, including the
case where the receivers decode different words. -/
@[expose] public section
namespace S7
open Finset Function Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] {i : ι} {r : ℕ}

theorem unit_tensor (i : ι) (U : Gate D) (x : ι → Register D) :
    atUnit i U (tensorKet x) = tensorKet (update x i (U (x i))) :=
  site_tensor i U.toLinearIsometry.toContinuousLinearMap x

theorem parallel_units (s : Fin r ↪ ι) (U : Fin r → Gate D) (x : ι → Register D) :
    ∃ y : ι → Register D, onReceivers (fun j => atUnit (s j) (U j)) (tensorKet x) = tensorKet y ∧
      (∀ j, y (s j) = U j (x (s j))) ∧ (∀ k, (∀ j, s j ≠ k) → y k = x k) := by
  induction r generalizing x with
  | zero => exact ⟨x,rfl,fun j => Fin.elim0 j,fun _ _ => rfl⟩
  | succ r ih =>
    let s' : Fin r ↪ ι := ⟨fun j => s j.succ, fun _ _ h => Fin.succ_injective _ (s.injective h)⟩
    have hne (j : Fin r) : s' j ≠ s 0 := s.injective.ne (Fin.succ_ne_zero j)
    obtain ⟨y,hy,h₁,h₂⟩ := ih s' (fun j => U j.succ) (update x (s 0) (U 0 (x (s 0))))
    refine ⟨y,?_,?_,?_⟩
    · rw [onReceivers,LinearIsometryEquiv.trans_apply,unit_tensor]
      exact hy
    · intro j
      cases j using Fin.cases with
      | zero => rw [h₂ _ hne,update_self]
      | succ j => exact (h₁ j).trans (congrArg (U j.succ) (update_of_ne (hne j) _ _))
    intro k hk
    rw [h₂ k (fun j => hk j.succ),update_of_ne (hk 0).symm]

theorem corrected_product (R : Receivers i r) (B : Register D →L[ℂ] Register D)
    (A : Fin r → Register D →L[ℂ] Register D) (U : Gate D) (V : Fin r → Gate D)
    (x : ι → Register D) (z : ι → D) :
    onReceivers (fun j => atUnit (R.sites j) (V j))
      (atUnit i U (seqOp r (fun j => atSite (R.sites j) (A j))
        (atSite i B (tensorKet x)))) z =
    U (B (x i)) (z i) * ∏ j, V j (A j (x (R.sites j))) (z (R.sites j)) := by
  obtain ⟨y,hy,h₁,h₂⟩ := parallel_sites R.sites A (update x i (B (x i)))
  obtain ⟨w,hw,h₃,h₄⟩ := parallel_units R.sites V (update y i (U (y i)))
  rw [site_tensor,hy,unit_tensor,hw]
  change (∏ j, w j (z j)) = _
  rw [product_roles R,h₄ _ R.other,update_self,h₂ _ R.other,update_self]
  congr 1
  exact prod_congr rfl fun j _ => by
    rw [h₃,update_of_ne (R.other j),h₁,update_of_ne (R.other j)]

end
end S7
