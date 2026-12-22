module

public import S7.Potential

/-! Lemma 7 for the integrated potential, including arbitrary unnormalized
proportions, the face of scale zero, and a vanishing spectator vector. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι : Type} {I : Finset ι} {b : ι → ℝ}

def sourceDomain (I : Finset ι) (b : ι → ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2*(∑ j ∈ I, b j) ≤ 1}

def sourceU (I : Finset ι) (b : ι → ℝ) (z : ℝ × ℝ) :=
  heightU I (fun j => z.2*b j) z.1

theorem distinguished_anti (hb : ∀ j ∈ I, 0 ≤ b j) {A B s : ℝ}
    (ha : 0 ≤ A) (hab : A ≤ B) (hs : (B,s) ∈ sourceDomain I b) :
    sourceU I b (B,s) ≤ sourceU I b (A,s) := by
  have hv : B + ∑ j ∈ I, s*b j ≤ 1 := by rw [← mul_sum]; exact hs.2.2
  have h := potential_jensen (univ : Finset Unit) (fun _ => 1) (fun _ => A) (fun _ => 1)
    (I:=I) (b:=fun j => s*b j) (A:=B) (fun j hj => mul_nonneg hs.2.1 (hb j hj))
    hs.1 hv (by simp) (by simp) (by simpa) (by simp)
    (by intro _ _; rw [one_mul]; linarith) (by simpa) (by simp)
  simpa [sourceU] using h

theorem source_domain_convex (I : Finset ι) (b : ι → ℝ) :
    Convex ℝ (sourceDomain I b) := by
  rintro ⟨A,s⟩ ⟨ha,hs,hu⟩ ⟨B,t⟩ ⟨hb,ht,hv⟩ a c h₁ h₂ he
  change 0 ≤ a*A+c*B ∧ 0 ≤ a*s+c*t ∧ a*A+c*B + (a*s+c*t)*(∑ j ∈ I, b j) ≤ 1
  dsimp only at *
  exact ⟨by positivity,by positivity,by
    linarith only [mul_le_mul_of_nonneg_left hu h₁,mul_le_mul_of_nonneg_left hv h₂,he]⟩

theorem distinguished_convex (hb : ∀ j ∈ I, 0 ≤ b j) :
    ConvexOn ℝ (sourceDomain I b) (sourceU I b) := by
  refine ⟨source_domain_convex I b,?_⟩
  rintro ⟨A,s⟩ hx ⟨B,t⟩ hy a c ha hc he
  have hxy := source_domain_convex I b hx hy ha hc he
  rcases ha.eq_or_lt with h|ha'
  · rw [← h] at he ⊢
    simp at he
    simp [he]
  rcases hc.eq_or_lt with h|hc'
  · rw [← h] at he ⊢
    simp at he
    simp [he]
  let u := a*s+c*t
  let C := a*A+c*B
  change sourceU I b (C,u) ≤ a*sourceU I b (A,s)+c*sourceU I b (B,t)
  change (C,u) ∈ sourceDomain I b at hxy
  have hs : 0 ≤ s := hx.2.1
  have ht : 0 ≤ t := hy.2.1
  rcases (show 0 ≤ u from hxy.2.1).eq_or_lt with hz|hu
  · have hs' : s = 0 := by
      have h0 : a*s = 0 := by unfold u at hz; nlinarith
      exact (mul_eq_zero.mp h0).resolve_left ha'.ne'
    have ht' : t = 0 := by
      have h0 : c*t = 0 := by unfold u at hz; nlinarith
      exact (mul_eq_zero.mp h0).resolve_left hc'.ne'
    have hu₀ (X : ℝ) (h : (X,0) ∈ sourceDomain I b) : sourceU I b (X,0) = 0 := by
      exact empty_pool_U (fun _ _ => by simp) h.1 (by simpa using h.2.2) (by simp)
    rw [← hz] at hxy ⊢
    rw [hs'] at hx ⊢
    rw [ht'] at hy ⊢
    rw [hu₀ C hxy,hu₀ A hx,hu₀ B hy]
    simp
  have hsum : ∑ j ∈ I, u*b j = u * ∑ j ∈ I, b j := (mul_sum _ _ _).symm
  have hav (x : ℝ) : x/u*(∑ j ∈ I, u*b j) = x*∑ j ∈ I, b j := by
    rw [hsum,← mul_assoc,div_mul_cancel₀ _ hu.ne']
  have h := potential_jensen (univ : Finset Bool)
    (fun z => if z then c else a) (fun z => if z then B else A) (fun z => if z then t/u else s/u)
    (I:=I) (b:=fun j => u*b j) (A:=C) (fun j hj => mul_nonneg hu.le (hb j hj)) hxy.1
    (by rw [hsum]; exact hxy.2.2)
    (by intro z _; cases z; exact ha; exact hc) (by simp [add_comm,he])
    (by intro z _; cases z; exact hx.1; exact hy.1)
    (by intro z _; cases z; exact div_nonneg hs hu.le; exact div_nonneg ht hu.le)
    (by
      intro z _
      cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true,hav]
      · exact hx.2.2
      exact hy.2.2)
    (by simp [C,add_comm])
    (by simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,← mul_div_assoc,
        ← add_div,add_comm (c*t)]
        exact div_self hu.ne')
  have hmul (x y : ℝ) : x/u*(u*y) = x*y := by rw [← mul_assoc,div_mul_cancel₀ _ hu.ne']
  simpa only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,hmul,
    add_comm (c*_ : ℝ),sourceU] using h

/-- Identify the integrated function with J minus the distinguished
party's entropy, in nats. The value of b at the distinguished site
is irrelevant. -/
theorem sourceU_formula [DecidableEq ι] (P : Finset ι) {i : ι} (hi : i ∈ P)
    (b : ι → ℝ) (z : ℝ × ℝ) :
    let a := fun j => if j = i then z.1 else z.2*b j
    sourceU (P.erase i) b z = commonJ P a - partyS P a i := by
  intro a
  have h : commonJ P a = heightJ (P.erase i) a (a i) := by
    unfold commonJ heightJ
    exact intervalIntegral.integral_congr fun t _ => own_erase hi a t
  let c := fun j => z.2*b j
  have he (j) (hj : j ∈ P.erase i) : a j = c j := ite_eq_right (mem_erase.mp hj).1
  have h₁ (t) : pool (P.erase i) a t = pool (P.erase i) c t :=
    sum_congr rfl (fun j hj => by rw [he j hj])
  have h₂ (t) : moving (P.erase i) a t = moving (P.erase i) c t :=
    sum_congr rfl (fun j hj => by rw [he j hj])
  have h₃ : ∑ j ∈ P.erase i, a j = ∑ j ∈ P.erase i, c j := sum_congr rfl he
  have hi' : a i = z.1 := ite_eq_left rfl
  rw [h,partyS,h₃,hi']
  unfold sourceU heightU heightJ ownSum
  simp only [h₁,h₂]
  rfl

end
end S7
