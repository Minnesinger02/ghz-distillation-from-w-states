module

public import S7.LetterRates

/-! Corollary 4 with every step charged at exactly the minimum receiver
loss. The auxiliary schedules with lower scores have the same supremum. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {b : ℕ} {a c : Fin (b+1) → ℝ} {g : ℝ}

inductive ExactSteps {r : ℕ} : (Fin r → ℝ) → (Fin r → ℝ) → ℝ → Prop where
  | stop {a : Fin r → ℝ} (ha : Valid univ a) : ExactSteps a a 0
  | step {a b c : Fin r → ℝ} {g u : ℝ} (i : Fin r) (h : WeakMove i a b)
      (hm : IsLeast {w | ∃ j, j ≠ i ∧ w = partyS univ a j-partyS univ b j} (g*log 2))
      (tail : ExactSteps b c u) : ExactSteps a c (g+u)

theorem exact_to_schedule (h : ExactSteps a c g) : Schedule univ a c g := by
  induction h with
  | stop ha => exact .stop ha
  | step i hw hm _ ih =>
    exact .step ⟨hw.ha,i,mem_univ _,hw.pos,hw.nn,hw.le,fun j hj =>
      ⟨hw.fixed j (mem_erase.mp hj).1,hm.2 ⟨j,(mem_erase.mp hj).1,rfl⟩⟩⟩ ih

theorem exact_domination {p q : ℕ → ℝ} (hb : 2 ≤ b) (h : Schedule (range (b+1)) p q g) :
    ∃ v, g ≤ v ∧ ExactSteps (indexed (b+1) p) (indexed (b+1) q) v := by
  induction h with
  | stop ha => exact ⟨0,le_rfl,.stop (index_valid ha)⟩
  | @step p l q x y h _ ih =>
    obtain ⟨i,hi,hp,hn,hl,hf⟩ := h.single
    let s : Fin (b+1) := ⟨i,mem_range.mp hi⟩
    let a := indexed (b+1) p
    let c := indexed (b+1) l
    let d := fun j => partyS univ a j-partyS univ c j
    have hm (j : Fin (b+1)) (hj : j ≠ s) : j.val ∈ (range (b+1)).erase i :=
      mem_erase.mpr ⟨fun h => hj (Fin.ext h),mem_range.mpr j.isLt⟩
    have hw : WeakMove s a c :=
      ⟨index_valid h.start,hp,hn,hl,fun j hj => (hf _ (hm j hj)).1⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image (univ.erase s) d
      (card_pos.mp (by rw [card_erase_of_mem (mem_univ s),card_univ,Fintype.card_fin]; omega))
    have he : x ≤ d j/log 2 := by
      rw [le_div_iff₀ log_two_pos]
      unfold d a c
      rw [index_party,index_party]
      exact (hf _ (hm j (mem_erase.mp hj).1)).2
    obtain ⟨w,hu,hs⟩ := ih
    refine ⟨_,add_le_add he hu,.step s hw ?_ hs⟩
    rw [div_mul_cancel₀ _ log_two_pos.ne']
    refine ⟨⟨j,(mem_erase.mp hj).1,rfl⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hmin _ (mem_erase.mpr ⟨hk,mem_univ _⟩)

theorem separate_exact (hb : 2 ≤ b) (ha : Valid univ a) :
    IsLUB {g | ∃ c, ExactSteps a c g} (sepVal univ a) ∧ sepVal univ a ≤ Distillable a := by
  refine ⟨⟨?_,?_⟩,unequal_operational hb ha⟩
  · rintro g ⟨c,h⟩
    exact unequal_upper (by simpa using hb) (exact_to_schedule h)
  intro U hu
  rw [← sepVal_extendNat a]
  apply (unequal_optimal hb (extendNat_valid ha)).2
  rintro x ⟨c,h⟩
  obtain ⟨v,hv,hs⟩ := exact_domination hb h
  rw [indexed_extendNat] at hs
  exact hv.trans (hu ⟨_,hs⟩)

end
end S7
