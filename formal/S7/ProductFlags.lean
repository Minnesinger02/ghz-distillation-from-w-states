module

public import S7.Information
public import S7.Shortfall

/-! Product eigenbases in Lemma 3. Reindex the joint atoms, allowing
a word-dependent sorting of the eigenvalues. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {W E ι Ω : Type} [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [DecidableEq ι] [Fintype Ω] {n m : ℕ} (F : Flags W E n m)

structure ProductBasis (F : Flags W E n m) (p q a : ι → Ω → ℝ) where
  index : (ι → Ω) ≃ W × Fin n × Fin m
  given : ∀ x, F.p (index x).1 (index x).2.1 = ∏ i, p i (x i)
  mean : ∀ x, F.q (index x).2.2 = ∏ i, q i (x i)
  mass : ∀ x, jointMass F (index x).1 (index x).2.1 (index x).2.2 /
    (Fintype.card W:ℝ) = ∏ i, a i (x i)

theorem product_statistic {p q a : ι → Ω → ℝ} (B : ProductBasis F p q a) (g : ℝ → ℝ) :
    avg (fun w => ∑ j, ∑ k, jointMass F w j k * g (log (F.p w j)-log (F.q k))) =
      ∑ x : ι → Ω, (∏ i, a i (x i))*g (∑ i, (log (p i (x i))-log (q i (x i)))) := by
  let h := fun z : W × Fin n × Fin m => jointMass F z.1 z.2.1 z.2.2 / (Fintype.card W:ℝ)
    * g (log (F.p z.1 z.2.1)-log (F.q z.2.2))
  have he : ∑ z, h z = avg (fun w => ∑ j, ∑ k, jointMass F w j k *
      g (log (F.p w j)-log (F.q k))) := by
    simp only [h,Fintype.sum_prod_type,avg,div_mul_eq_mul_div,← sum_div]
  rw [← he,← B.index.sum_comp h]
  refine sum_congr rfl fun x _ => ?_
  unfold h
  rw [B.mass, B.given, B.mean]
  rcases (joint_mass_nn F (B.index x).1 (B.index x).2.1 (B.index x).2.2).eq_or_lt with hz|hz
  · rw [← B.mass,← hz,zero_div,zero_mul,zero_mul]
  obtain ⟨hp,hq⟩ := mass_support F _ _ _ hz
  rw [B.given] at hp
  rw [B.mean] at hq
  rw [log_prod (prod_ne_zero_iff.mp hp.ne'),log_prod (prod_ne_zero_iff.mp hq.ne'),
    sum_sub_distrib]

theorem product_information_tail {p q a : ι → Ω → ℝ} (B : ProductBasis F p q a)
    (s : ι → ℝ) (t : ℝ) :
    lowTail F ((∑ i, s i)-t) =
      badMass a (fun i z => s i - (log (p i z)-log (q i z))) t := by
  have h := product_statistic F B (fun y => if y < (∑ i, s i)-t then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [information_tail,h,badMass]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_sub_distrib,lt_sub_comm]

theorem product_variance (a X : ι → Ω → ℝ) (hn : ∀ i, ∑ z, a i z = 1)
    (hc : ∀ i, ∑ z, a i z*X i z = 0) :
    ∑ x : ι → Ω, (∏ i, a i (x i))*(∑ i, X i (x i))^2 = sumVar a X := by
  let u := fun i j k (z : Ω) =>
    a k z*(if k = i then X k z else 1)*(if k = j then X k z else 1)
  have hh i j : (∑ x : ι → Ω, (∏ k, a k (x k))*(X i (x i)*X j (x j))) =
      if j = i then ∑ z, a i z*X i z^2 else 0 := by
    have he : (∑ x : ι → Ω, (∏ k, a k (x k))*(X i (x i)*X j (x j))) =
        ∏ k, ∑ z, u i j k z := by
      rw [Fintype.prod_sum]
      simp only [u,prod_mul_distrib,mul_assoc]
      simp
    rw [he]
    split
    next h =>
      subst j
      rw [prod_eq_single i]
      · simp [u,sq,mul_assoc]
      · intro j _ hji
        simp [u,hji,hn]
      simp
    next h =>
      exact prod_eq_zero (mem_univ i) (by simp [u,Ne.symm h,hc])
  have he (x : ι → Ω) :
      (∏ k, a k (x k))*(∑ i, X i (x i))^2 =
        ∑ i, ∑ j, (∏ k, a k (x k))*(X i (x i)*X j (x j)) := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [hh]
  simp

theorem product_moment {p q a : ι → Ω → ℝ} (B : ProductBasis F p q a)
    (s : ι → ℝ) (hn : ∀ i, ∑ z, a i z = 1)
    (hc : ∀ i, ∑ z, a i z * (log (p i z)-log (q i z)) = s i) :
    moment F (∑ i, s i) =
      sumVar a (fun i z => (log (p i z)-log (q i z))-s i) := by
  have hh i : ∑ z, a i z*((log (p i z)-log (q i z))-s i) = 0 := by
    simp_rw [mul_sub (a i _) (log _ - _),sum_sub_distrib,hc,← sum_mul,hn,one_mul,sub_self]
  have h := product_statistic F B (fun y => (y-∑ i, s i)^2)
  rw [← product_variance a _ hn hh]
  simpa only [moment,jointMass,mul_sum,mul_assoc,sum_sub_distrib] using h

end
end S7
