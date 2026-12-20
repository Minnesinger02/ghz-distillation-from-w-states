module

public import S7.Clipping

/-! Finite paths scored by the sum over receivers in nats. The
permutation normalization is handled separately. -/
@[expose] public section
namespace S7
open Finset Real MeasureTheory
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def totalS (a : ι → ℝ) := ∑ i, partyS univ a i
def pay (i : ι) (a b : ι → ℝ) :=
  (∑ j ∈ univ.erase i, partyS univ a j) - ∑ j ∈ univ.erase i, partyS univ b j

inductive Pooled : (ι → ℝ) → (ι → ℝ) → ℝ → Prop where
  | stop {a : ι → ℝ} : Valid univ a → Pooled a a 0
  | move {a b d : ι → ℝ} {g : ℝ} (i : ι) :
      Valid univ a → 0 < a i → 0 ≤ b i → b i ≤ a i →
      (∀ j, j ≠ i → b j = a j) → Pooled b d g → Pooled a d (pay i a b + g)

theorem pooled_append {a b c : ι → ℝ} {g h : ℝ} (ha : Pooled a b g) (hb : Pooled b c h) :
    Pooled a c (g+h) := by
  induction ha with
  | stop => rwa [zero_add]
  | move i hv hp hn hl he _ ih =>
    rw [add_assoc]
    exact .move i hv hp hn hl he (ih hb)

theorem pooled_upper {a b : ι → ℝ} {g : ℝ} (hr : 2 ≤ Fintype.card ι) (h : Pooled a b g) :
    g ≤ ((Fintype.card ι:ℝ)-1)*potential univ a := by
  have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hP : 2 ≤ (univ : Finset ι).card := by simpa
  induction h with
  | stop h => exact mul_nonneg (by linarith) (potential_nonneg hP h.nn h.norm)
  | @move a b d g i h hp hn hl he _ ih =>
    have hm : a i * (b i / a i) = b i := mul_div_cancel₀ _ hp.ne'
    have hh := receiver_potential (mem_univ i) hP a ({()} : Finset Unit) (fun _ => 1)
      (fun _ => 1) (fun _ => b i/a i) (fun _ => b) h.nn h.norm
      (by simp) (by simp) (by simp) (fun _ _ => div_nonneg hn hp.le)
      (by
        intro _ _
        rw [hm,mul_one]
        exact (add_le_add_left hl _).trans (by rw [add_sum_erase _ _ (mem_univ i)]; exact h.norm))
      (by simp) (by simpa using (div_le_one hp).mpr hl) (by simp [hm])
      (fun _ _ j hj => by simpa using he j (mem_erase.mp hj).1)
    simp only [sum_singleton,one_mul,card_univ] at hh
    unfold pay
    linarith

def upperFee (a : ι → ℝ) (x y : ℝ) (i : ι) :=
  ownValue (a i) (pool (univ.erase i) a x) x -
    ownValue (a i) (pool (univ.erase i) a x) y

theorem band_fee {a : ι → ℝ} (ha : Valid univ a) (hr : 2 ≤ Fintype.card ι)
    {x y c : ℝ} (hy : 0 < y) (hl : y ≤ x) (hx : x ≤ 1) (hc : 1 ≤ c) (hs : x ≤ c*y) :
    (∑ i, upperFee a x y i) ≤ c*(∫ t in y..x, totalOwn univ a t) := by
  let D := fun i => ownRate (a i) (pool (univ.erase i) a x)
  have H (i) := own_integral
    (sum_nonneg (s:=univ.erase i) (f:=fun j => min (a j) x)
      fun j _ => le_min (ha.nn j (mem_univ _)) (hy.le.trans hl))
    hy hl (clip_bound ha (mem_univ i) (hy.le.trans hl))
  have hI (i) (_ : i ∈ (univ : Finset ι)) : IntervalIntegrable (D i) volume y x := (H i).1
  have hi : IntervalIntegrable (totalOwn univ a) volume 0 1 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    rw [show totalOwn univ a = ownSum (univ.erase i) a (a i)
      from funext (own_erase (mem_univ i) a)]
    exact (height_rep (fun j _ => ha.nn j (mem_univ _)) (ha.nn i (mem_univ _))
      (by rw [add_sum_erase _ _ (mem_univ i)]; exact ha.norm)).1
  have hJ : IntervalIntegrable (totalOwn univ a) volume y x := hi.mono_set (by
    rw [Set.uIcc_of_le hl,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hy.le hx)
  have he : (∑ i, upperFee a x y i) = ∫ t in y..x, ∑ i, D i t := by
    rw [intervalIntegral.integral_finsetSum hI]
    exact sum_congr rfl fun i _ => (H i).2.symm
  rw [he,← intervalIntegral.integral_const_mul]
  have hint : IntervalIntegrable (fun t => ∑ i, D i t) volume y x := by
    rw [show (fun t => ∑ i, D i t) = ∑ i, D i by funext t; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum univ hI
  refine intervalIntegral.integral_mono_on_of_le_Ioo hl hint (hJ.const_mul c) ?_
  intro t ht
  exact own_majorant ha hy hc hs ht

end
end S7
