module

public import S7.Sweep

/-! Inserting any strictly interior level improves an ideal balanced sweep.
The proof works down to zero without differentiating at the vacuum.
Entropies and credits in this file use natural logarithms. -/
@[expose] public section
namespace S7
open Real Set Finset
noncomputable section

theorem phi_strict_concave {x y h : ℝ} (hy : 0 ≤ y) (hyx : y < x)
    (hu : x*h ≤ 1/4) : StrictConcaveOn ℝ (Icc 0 h) (phi x y) := by
  have hx := hy.trans_lt hyx
  have hd (z : ℝ) (hz : z ∈ Ioo 0 h) :=
    phi_derivs hy hyx hz.1 ((mul_lt_mul_of_pos_left hz.2 hx).trans_le hu)
  have hm : StrictAntiOn (phiD x y) (Ioo 0 h) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    · exact fun z hz => (hd z hz).2.1.continuousAt.continuousWithinAt
    rw [isOpen_Ioo.interior_eq]
    intro z hz
    rw [(hd z hz).2.1.deriv]
    exact neg_neg_of_pos ((div_pos (sub_pos.mpr hyx) (mul_pos zero_lt_two hz.1)).trans_le
      (hd z hz).2.2.1)
  have hc : Continuous (phi x y) := by unfold phi; have := f_continuous; fun_prop
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc ..) hc.continuousOn
  rw [interior_Icc]
  intro z hz u hu' hzu
  rw [(hd z hz).1.deriv, (hd u hu').1.deriv]
  exact hm hz hu' hzu

theorem secant_shift_strict {F : ℝ → ℝ} {s : Set ℝ} (hf : StrictConcaveOn ℝ s F)
    {a b c d : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a < b) (hcd : c < d) (hac : a < c) (hbd : b < d) :
    (F d - F c) / (d - c) < (F b - F a) / (b - a) := by
  have had := hab.trans hbd
  have h₁ := hf.secant_strict_mono hd ha hc had.ne hcd.ne hac
  have h₂ := hf.secant_strict_mono ha hb hd hab.ne' had.ne' hbd
  rw [← neg_div_neg_eq (F c-F d), ← neg_div_neg_eq (F a-F d), neg_sub, neg_sub,
    neg_sub, neg_sub] at h₁
  exact h₁.trans h₂

theorem gap_shrink_strict {F : ℝ → ℝ} {s : Set ℝ} (hf : StrictConcaveOn ℝ s F)
    {l c h t : ℝ} (hl : l ∈ s) (hc : c ∈ s) (hh : h ∈ s)
    (hlc : l < c) (hch : c < h) (ht : t ∈ Ioo (0:ℝ) 1) :
    gap F c h t < gap F l h t ∧ gap F l c t < gap F l h t := by
  have ht₀ := ht.1
  have ht₁ := sub_pos.mpr ht.2
  let M := (1-t)*l+t*h
  let U := (1-t)*c+t*h
  let V := (1-t)*l+t*c
  have he {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : (1-t)*a+t*b ∈ s := by
    simpa only [smul_eq_mul] using hf.1 ha hb ht₁.le ht₀.le (sub_add_cancel 1 t)
  have hM : M ∈ s := he hl hh
  have hU : U ∈ s := he hc hh
  have hV : V ∈ s := he hl hc
  have hlM : l < M := by unfold M; nlinarith [mul_pos ht₀ (sub_pos.mpr (hlc.trans hch))]
  have hMh : M < h := by unfold M; nlinarith [mul_pos ht₁ (sub_pos.mpr (hlc.trans hch))]
  have hcU : c < U := by unfold U; nlinarith [mul_pos ht₀ (sub_pos.mpr hch)]
  have hVc : V < c := by unfold V; nlinarith [mul_pos ht₁ (sub_pos.mpr hlc)]
  have hMU : U-M = (1-t)*(c-l) := by unfold M U; ring
  have hVM : M-V = t*(h-c) := by unfold M V; ring
  constructor
  · have h₁ := secant_shift_strict hf hl hc hM hU hlc
      (sub_pos.mp (hMU.symm ▸ mul_pos ht₁ (sub_pos.mpr hlc))) hlM hcU
    rw [hMU, div_mul_eq_div_div, div_lt_div_iff_of_pos_right (sub_pos.mpr hlc),
      div_lt_iff₀ ht₁] at h₁
    unfold gap
    change F U - _ < F M - _
    linarith
  · have h₂ := secant_shift_strict hf hV hM hc hh
      (sub_pos.mp (hVM.symm ▸ mul_pos ht₀ (sub_pos.mpr hch))) hch hVc hMh
    rw [hVM, div_mul_eq_div_div, div_lt_div_iff_of_pos_right (sub_pos.mpr hch),
      lt_div_iff₀ ht₀] at h₂
    unfold gap
    change F V - _ < F M - _
    linarith


theorem balanced_refinement_strict {b : ℕ} (hb : 2 ≤ b) {x c y : ℝ} (hy : 0 ≤ y)
    (hyc : y < c) (hcx : c < x) (hu : ((b:ℝ)+1)*x ≤ 1) :
    balanced b x y < balanced b x c + balanced b c y := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hc := hy.trans_lt hyc
  have hx := hc.trans hcx
  have hv := det_feasible hx.le (mul_pos hp hx).le (by linarith)
  have hf := phi_strict_concave hc.le hcx hv
  have hg := phi_strict_concave hy hyc
    ((mul_le_mul_of_nonneg_right hcx.le (mul_pos hp hx).le).trans hv)
  have h₁ := mul_lt_mul_of_pos_left hyc hp
  have h₂ := mul_lt_mul_of_pos_left hcx hp
  have hy' : (b:ℝ)*y ∈ Icc 0 ((b:ℝ)*x) := ⟨by positivity, (h₁.trans h₂).le⟩
  have hc' : (b:ℝ)*c ∈ Icc 0 ((b:ℝ)*x) := ⟨by positivity, h₂.le⟩
  have hx' := Set.right_mem_Icc.mpr (mul_pos hp hx).le
  have hi (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      gap (phi x c) (b*c) (b*x) t + gap (phi c y) (b*y) (b*c) t <
      gap (phi x y) (b*y) (b*x) t := by
    have h := add_lt_add (gap_shrink_strict hf hy' hc' hx' h₁ h₂ ht).1
      (gap_shrink_strict hg hy' hc' hx' h₁ h₂ ht).2
    apply h.trans_eq
    unfold gap phi
    ring
  have h : sweepLoss b x c + sweepLoss b c y < sweepLoss b x y := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_add, sweep_deficit hb, sweep_deficit hb, sweep_deficit hb, ← sum_add_distrib]
    refine sum_lt_sum (fun k hk => ?_) ⟨1, mem_range.mpr (by omega), hi _ ?_⟩
    · have ht : point b k ∈ Icc (0:ℝ) 1 :=
        ⟨by unfold point; positivity, (div_le_one hp).mpr
          (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk)))⟩
      rcases ht.1.eq_or_lt with e|l
      · simp [← e, gap]
      rcases ht.2.eq_or_lt with e|u
      · simp [e, gap]
      exact (hi _ ⟨l,u⟩).le
    unfold point
    exact ⟨by positivity, (div_lt_one hp).mpr (by exact_mod_cast (show 1 < b by omega))⟩
  unfold sweepLoss entropyDiff at h
  linarith only [h]

end
end S7
