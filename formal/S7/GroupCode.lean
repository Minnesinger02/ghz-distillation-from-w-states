module

public import S7.ProductFlags
public import S7.ScheduleCode

/-! Theorem 6, step 4. Instantiate the integer choice of group size
with the product spectral law. A zero-bit group announces its word. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem group_code {E A W Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype W] [DecidableEq W] [Fintype Ω]
    {n m r N : ℕ} {F : Fin r → Flags W E n m} (I : JointInput F A)
    (p q u : Fin r → Fin N → Ω → ℝ) (B : ∀ j, ProductBasis (F j) (p j) (q j) (u j))
    (s : Fin r → Fin N → ℝ) {S t a b K : ℝ} (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b)
    (hL : Fintype.card W = 2^N) (hS : S ≤ N*log 2) (hs : ∀ j, S ≤ ∑ i, s j i)
    (hp : ∀ j i z, 0 ≤ u j i z) (hn : ∀ j i, ∑ z, u j i z = 1)
    (hm : ∀ j i, ∑ z, u j i z*(log (p j i z)-log (q j i z)) = s j i)
    (hb : ∀ j i z, |s j i-(log (p j i z)-log (q j i z))| ≤ K)
    (h1 : ∀ j, 4*a*sumVar (u j) (fun i z => s j i-(log (p j i z)-log (q j i z))) ≤ t^2)
    (h2 : 2*a*K ≤ t) :
    S/log 2 - (groupBits S t b:ℝ) ≤ 1+(t+b)/log 2 ∧
      HasCode I (2^groupBits S t b) (√(20*r*exp (-a))) := by
  obtain ⟨hN,hl,hsize⟩ := group_round hS ht.le (ha.le.trans hab)
  refine ⟨hl,?_⟩
  rcases (groupBits S t b).eq_zero_or_pos with h|h
  · rw [h,pow_zero]
    exact code_relax (announce_word I) (sqrt_nonneg _)
  have hc (j i) : ∑ z, u j i z*(s j i-(log (p j i z)-log (q j i z))) = 0 := by
    simp_rw [mul_sub (u j i _) (s j i),sum_sub_distrib,hm,← sum_mul,hn,one_mul,sub_self]
  have hd : 2^groupBits S t b ∣ Fintype.card W := hL.symm ▸ pow_dvd_pow 2 hN
  have hw : 2 ≤ Fintype.card W := by
    rw [hL]
    exact le_self_pow₀ (by norm_num) (by omega)
  refine product_code I (fun j => ∑ i, s j i) u
    (fun j i z => s j i-(log (p j i z)-log (q j i z))) ht ha hp hn hc hb h1 h2
    (fun j => product_information_tail _ (B j) _ _) hd hw (by positivity) ?_
  intro j
  exact (hsize h).trans (exp_le_exp.mpr (by linarith [hs j]))

end
end S7
