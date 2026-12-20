module

public import S7.Band
public import S7.Sampling

/-! Supremum of the receiver averages. Every finite path has a
concrete finite realizing set of role permutations. -/
@[expose] public section
namespace S7
open Finset Filter Topology Equiv
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℝ}

theorem clipped_limit (h : Valid univ a) {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ => totalS (clipped a (c⁻¹^n))) atTop (𝓝 0) := by
  have hp := zero_lt_one.trans hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hc)
  have he : clipped a 0 = fun _ => 0 := by
    funext j; exact min_eq_right (h.nn _ (mem_univ j))
  have hz : totalS (clipped a 0) = 0 := by rw [he]; simp [totalS,partyS]
  have hv : Continuous (fun t => totalS (clipped a t)) := by
    unfold totalS partyS clipped
    have := f_continuous
    fun_prop
  simpa only [Function.comp_def,hz] using (hv.tendsto 0).comp ht

theorem pooled_optimal (h : Valid univ a) (hr : 2 ≤ Fintype.card ι) :
    IsLUB {g | ∃ b, Pooled a b g} (((Fintype.card ι:ℝ)-1)*potential univ a) := by
  constructor
  · rintro _ ⟨_,hg⟩; exact pooled_upper hr hg
  intro R hR
  have hh (c : ℝ) (hc : 1 < c) : totalS a-c*commonJ univ a ≤ R := by
    have hp := zero_lt_one.trans hc
    have ht := (tendsto_const_nhds (x:=totalS a) |>.sub (clipped_limit h hc)).sub_const
      (c*commonJ univ a)
    rw [sub_zero] at ht
    apply le_of_tendsto ht
    filter_upwards with n
    obtain ⟨g,hg,hg'⟩ := geometric_path h hr hc n
    have hi : 0 ≤ partialJ a (c⁻¹^n) := by
      unfold partialJ
      have hi := partial_integrable h hr (pow_nonneg (inv_nonneg.mpr hp.le) n)
        (pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hc.le))
      have hh := intervalIntegral.integral_mono_on_of_le_Ioo (pow_nonneg (inv_nonneg.mpr hp.le) n)
        (intervalIntegrable_const (c:=(0:ℝ))) hi (fun t ht => totalOwn_nn h ht.1)
      simpa using hh
    have hh := hR (a:=g) ⟨_,hg⟩
    change totalS a - totalS (clipped a (c⁻¹^n))-c*commonJ univ a ≤ R
    linarith only [hg',hh,mul_nonneg hp.le hi]
  have hlim : Tendsto (fun x : ℝ => totalS a-x*commonJ univ a) (𝓝[>] 1)
      (𝓝 (totalS a-1*commonJ univ a)) :=
    (continuous_const.sub (continuous_id'.mul continuous_const)).continuousWithinAt
  have hb := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono hh)
  have h2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  rw [potential,card_univ,mul_div_cancel₀ _ (by linarith)]
  simpa only [one_mul,totalS] using hb

/-- The conditional role counts are equal for all distinct receivers
of a fixed physical sender. This sums actual permutations, with repeats. -/
def roleSum (i s j : ι) (v : ι → ℝ) :=
  ∑ σ : Perm ι, if σ i = s then v (σ.symm j) else 0

theorem role_equal (i s j k : ι) (v : ι → ℝ) (hj : j ≠ s) (hk : k ≠ s) :
    roleSum i s j v = roleSum i s k v := by
  let e := swap j k
  have he : e s = s := swap_apply_of_ne_of_ne hj.symm hk.symm
  have he' : e.symm k = j := by simp [e]
  let u := (Equiv.refl ι).equivCongr e
  unfold roleSum
  rw [← u.sum_comp (fun σ : Perm ι => if σ i = s then v (σ.symm k) else 0)]
  refine sum_congr rfl fun σ _ => ?_
  change (if σ i = s then v (σ.symm j) else 0) =
    if e (σ i) = s then v (σ.symm (e.symm k)) else 0
  simp only [he',show e (σ i) = s ↔ σ i = s by rw [← he,e.apply_eq_iff_eq,he]]

theorem role_average (i s j : ι) (v : ι → ℝ) (hj : j ≠ s) :
    ((Fintype.card ι:ℝ)-1)*roleSum i s j v =
      (∑ σ : Perm ι, if σ i = s then (1:ℝ) else 0) * (∑ k ∈ univ.erase i,v k) := by
  have hc : ((univ.erase s).card:ℝ) = (Fintype.card ι:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ s),Nat.cast_sub (card_pos.mpr ⟨s,mem_univ s⟩),
      Nat.cast_one,card_univ]
  rw [← hc,← nsmul_eq_mul,← sum_const,sum_mul]
  rw [sum_congr rfl (show ∀ k ∈ univ.erase s, roleSum i s j v = roleSum i s k v from
    fun k hk => role_equal i s j k v hj (mem_erase.mp hk).1)]
  unfold roleSum
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  by_cases he : σ i = s
  · subst s
    simp only [ite_true,one_mul,sum_erase_eq_sub (mem_univ _),symm_apply_apply]
    rw [Equiv.sum_comp σ.symm v]
  simp [he]

end
end S7
