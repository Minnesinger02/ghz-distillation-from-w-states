module

public import S7.LocalPlan

/-! Exact tensor factorization of site maps. These identities apply to
arbitrary product inputs, so they also determine every matrix column. -/
@[expose] public section
namespace S7
open Finset Function Real
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] {i : ι} {r : ℕ}

theorem product_roles (R : Receivers i r) (u : ι → ℂ) :
    (∏ j, u j) = u i * ∏ k, u (R.sites k) := by
  rw [← mul_prod_erase _ u (mem_univ i)]
  congr 1
  symm
  apply prod_bij (fun k _ => R.sites k)
  · intro k _
    exact mem_erase.mpr ⟨R.other k,mem_univ _⟩
  · intro k _ j _ he
    exact R.sites.injective he
  · intro j hj
    obtain ⟨k,hk⟩ := R.all j (mem_erase.mp hj).1
    exact ⟨k,mem_univ _,hk⟩
  exact fun _ _ => rfl

theorem site_tensor (i : ι) (A : Register D →L[ℂ] Register D) (x : ι → Register D) :
    atSite i A (tensorKet x) = tensorKet (update x i (A (x i))) := by
  ext z
  let c := ∏ j ∈ univ.erase i, x j (z j)
  have he : fibre i (tensorKet x) z = c • x i := by
    ext d
    change (∏ j, x j (update z i d j)) = c * x i d
    rw [← prod_erase_mul _ _ (mem_univ i),update_self]
    exact congrArg (· * x i d) (prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  rw [atSite_apply,he,map_smul]
  change c * A (x i) (z i) = ∏ j, update x i (A (x i)) j (z j)
  rw [← prod_erase_mul _ _ (mem_univ i),update_self]
  exact congrArg (· * A (x i) (z i)) (prod_congr rfl fun j hj => by
    rw [update_of_ne (mem_erase.mp hj).1])

theorem parallel_sites (s : Fin r ↪ ι) (A : Fin r → Register D →L[ℂ] Register D)
    (x : ι → Register D) :
    ∃ y : ι → Register D, seqOp r (fun j => atSite (s j) (A j)) (tensorKet x) = tensorKet y ∧
      (∀ j, y (s j) = A j (x (s j))) ∧ (∀ i, (∀ j, s j ≠ i) → y i = x i) := by
  induction r with
  | zero => exact ⟨x,rfl,fun j => Fin.elim0 j,fun _ _ => rfl⟩
  | succ r ih =>
    let s' : Fin r ↪ ι := ⟨fun j => s j.succ, fun _ _ h => Fin.succ_injective _ (s.injective h)⟩
    obtain ⟨y,hy,h₁,h₂⟩ := ih s' (fun j => A j.succ)
    have hne (j : Fin r) : s' j ≠ s 0 := s.injective.ne (Fin.succ_ne_zero j)
    refine ⟨update y (s 0) (A 0 (y (s 0))),?_,?_,?_⟩
    · change atSite (s 0) (A 0) (seqOp r (fun j => atSite (s' j) (A j.succ)) (tensorKet x)) = _
      rw [hy,site_tensor]
    · intro j
      cases j using Fin.cases with
      | zero => rw [update_self,h₂ _ hne]
      | succ j =>
        rw [update_of_ne (show s j.succ ≠ s 0 from hne j)]
        exact h₁ j
    intro j hj
    rw [update_of_ne (hj 0).symm]
    exact h₂ j fun k => hj k.succ

theorem sites_after_sender (R : Receivers i r) (B : Register D →L[ℂ] Register D)
    (A : Fin r → Register D →L[ℂ] Register D) (x : ι → Register D) (z : ι → D) :
    seqOp r (fun j => atSite (R.sites j) (A j)) (atSite i B (tensorKet x)) z =
    B (x i) (z i) * ∏ j, A j (x (R.sites j)) (z (R.sites j)) := by
  rw [site_tensor]
  obtain ⟨y,hy,h₁,h₂⟩ := parallel_sites R.sites A (update x i (B (x i)))
  rw [hy]
  change (∏ j, y j (z j)) = _
  rw [product_roles R,h₂ _ R.other,update_self]
  congr 1
  exact prod_congr rfl fun j _ => by rw [h₁,update_of_ne (R.other j)]

end
end S7
