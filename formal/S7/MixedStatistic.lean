module

public import S7.MixedFlags

/-! Independent spectral atoms with dependent types. Zeros of either
density are handled before expanding a logarithm of a product. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {W E ι : Type} [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)] {n m : ℕ} (F : Flags W E n m)

def mixedVar (p x : ∀ i, Ω i → ℝ) := ∑ i, ∑ z, p i z * (x i z)^2

def mixedBad (p x : ∀ i, Ω i → ℝ) (t : ℝ) :=
  ∑ z : ∀ i, Ω i, if t < ∑ i, x i (z i) then ∏ i, p i (z i) else 0

structure MixedBasis (F : Flags W E n m) (p q a : ∀ i, Ω i → ℝ) where
  index : (∀ i, Ω i) ≃ W × Fin n × Fin m
  given : ∀ x, F.p (index x).1 (index x).2.1 = ∏ i, p i (x i)
  mean : ∀ x, F.q (index x).2.2 = ∏ i, q i (x i)
  mass : ∀ x, jointMass F (index x).1 (index x).2.1 (index x).2.2 /
    (Fintype.card W:ℝ) = ∏ i, a i (x i)

theorem mixed_statistic {p q a : ∀ i, Ω i → ℝ} (B : MixedBasis F p q a) (g : ℝ → ℝ) :
    avg (fun w => ∑ j, ∑ k, jointMass F w j k * g (log (F.p w j)-log (F.q k))) =
      ∑ x : ∀ i, Ω i, (∏ i, a i (x i))*g (∑ i, (log (p i (x i))-log (q i (x i)))) := by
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

theorem mixed_information_tail {p q a : ∀ i, Ω i → ℝ} (B : MixedBasis F p q a)
    (s : ι → ℝ) (t : ℝ) :
    lowTail F ((∑ i, s i)-t) =
      mixedBad a (fun i z => s i - (log (p i z)-log (q i z))) t := by
  have h := mixed_statistic F B (fun y => if y < (∑ i, s i)-t then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [information_tail,h,mixedBad]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_sub_distrib,lt_sub_comm]

theorem mixed_variance (a X : ∀ i, Ω i → ℝ) (hn : ∀ i, ∑ z, a i z = 1)
    (hc : ∀ i, ∑ z, a i z*X i z = 0) :
    ∑ x : ∀ i, Ω i, (∏ i, a i (x i))*(∑ i, X i (x i))^2 = mixedVar a X := by
  let u := fun i j k (z : Ω k) =>
    a k z*(if k = i then X k z else 1)*(if k = j then X k z else 1)
  have hh i j : (∑ x : ∀ i, Ω i, (∏ k, a k (x k))*(X i (x i)*X j (x j))) =
      if j = i then ∑ z, a i z*X i z^2 else 0 := by
    have he : (∑ x : ∀ i, Ω i, (∏ k, a k (x k))*(X i (x i)*X j (x j))) =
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
  have he (x : ∀ i, Ω i) :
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

theorem mixed_moment {p q a : ∀ i, Ω i → ℝ} (B : MixedBasis F p q a)
    (s : ι → ℝ) (hn : ∀ i, ∑ z, a i z = 1)
    (hc : ∀ i, ∑ z, a i z * (log (p i z)-log (q i z)) = s i) :
    moment F (∑ i, s i) =
      mixedVar a (fun i z => (log (p i z)-log (q i z))-s i) := by
  have hh i : ∑ z, a i z*((log (p i z)-log (q i z))-s i) = 0 := by
    simp_rw [mul_sub (a i _) (log _ - _),sum_sub_distrib,hc,← sum_mul,hn,one_mul,sub_self]
  have h := mixed_statistic F B (fun y => (y-∑ i, s i)^2)
  rw [← mixed_variance a _ hn hh]
  simpa only [moment,jointMass,mul_sum,mul_assoc,sum_sub_distrib] using h

end
end S7
