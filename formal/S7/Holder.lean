module

public import S7.Rates
public import Mathlib.Analysis.MeanInequalities

/-! A homogeneous finite Hölder inequality. Integer powers avoid fractional
exponents when the interpolation and row bounds are applied together. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem holder_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : ℝ} (hm : 0 < Fintype.card ι) (hC : 0 < C) (v : κ → ℝ)
    (g : ι → κ → ℝ) (hv : ∀ k, 0 ≤ v k) (hg : ∀ i k, 0 ≤ g i k)
    (h : ∀ k, v k ^ Fintype.card ι ≤ C * ∏ i, g i k) :
    (∑ k, v k) ^ Fintype.card ι ≤ C * ∏ i, ∑ k, g i k := by
  classical
  let m := Fintype.card ι
  let S := ∑ k, v k
  let G := fun i => ∑ k, g i k
  have hn : ∀ i, 0 ≤ G i := fun i => sum_nonneg fun k _ => hg i k
  have hs : 0 ≤ S := sum_nonneg fun k _ => hv k
  rcases hs.eq_or_lt with he|hp
  · change S^m ≤ C * ∏ i, G i
    rw [← he,zero_pow hm.ne']
    exact mul_nonneg hC.le (prod_nonneg fun i _ => hn i)
  obtain ⟨j,hj,hjv⟩ := (sum_pos_iff_of_nonneg (f:=v) (fun k _ => hv k)).mp hp
  have hpG (i) : 0 < G i := by
    have ht : 0 < g i j := by
      rcases (hg i j).eq_or_lt with he|hl
      · have hz := prod_eq_zero (f:=fun i => g i j) (mem_univ i) he.symm
        have hu := (pow_pos hjv _).trans_le (h j)
        rw [hz,mul_zero] at hu
        exact (lt_irrefl _ hu).elim
      exact hl
    exact ht.trans_le (single_le_sum (f:=g i) (fun k _ => hg i k) hj)
  have hpP := prod_pos (s:=univ) (f:=G) (fun i _ => hpG i)
  let z := fun k i => g i k / G i
  have hz (k i) : 0 ≤ z k i := div_nonneg (hg i k) (hn i)
  let a := fun k => (∑ i, z k i) / (m:ℝ)
  have ha (k) : 0 ≤ a k := div_nonneg (sum_nonneg fun i _ => hz k i) (by positivity)
  have hsa : ∑ k, a k = 1 := by
    unfold a z
    rw [← sum_div,sum_comm]
    simp_rw [← sum_div,show ∀ i, (∑ k, g i k) / G i = 1 from fun i => div_self (hpG i).ne']
    simp [m, hm.ne']
  have hag (k) : ∏ i, z k i ≤ a k ^ m := by
    have hw : 0 < ∑ _i : ι, (1:ℝ) := by simpa using hm
    have ht := geom_mean_le_arith_mean univ (fun _ => 1) (z k)
      (fun _ _ => zero_le_one) hw (fun i _ => hz k i)
    simp only [rpow_one,one_mul,sum_const,nsmul_eq_mul,card_univ,mul_one] at ht
    have hl := pow_le_pow_left₀ (rpow_nonneg (prod_nonneg fun i _ => hz k i) _) ht m
    rw [rpow_inv_natCast_pow (prod_nonneg fun i _ => hz k i) hm.ne'] at hl
    exact hl
  by_contra! H
  have less (k) (hk : 0 < v k) : v k/S < a k := by
    refine lt_of_pow_lt_pow_left₀ m (ha k) (lt_of_lt_of_le ?_ (hag k))
    unfold z
    rw [div_pow,prod_div_distrib,div_lt_div_iff₀ (pow_pos hp m) hpP]
    have ht : 0 < ∏ i, g i k :=
      pos_of_mul_pos_right ((pow_pos hk _).trans_le (h k)) hC.le
    calc
      _ ≤ (C * ∏ i, g i k) * ∏ i, G i := mul_le_mul_of_nonneg_right (h k) hpP.le
      _ = (∏ i, g i k) * (C * ∏ i, G i) := by ring
      _ < _ := mul_lt_mul_of_pos_left H ht
  have hl : (∑ k, v k / S) < ∑ k, a k := by
    refine sum_lt_sum (fun k _ => ?_) ⟨j,hj,less j hjv⟩
    rcases (hv k).eq_or_lt with he|hk
    · rw [← he,zero_div]; exact ha k
    exact (less k hk).le
  rw [← sum_div, div_self hp.ne', hsa] at hl
  exact lt_irrefl _ hl

end
end S7
