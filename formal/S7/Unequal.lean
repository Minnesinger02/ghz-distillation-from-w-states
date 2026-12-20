module

public import S7.Secants

/-! Upper bound for every separate coordinate schedule, Corollary 4. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem across_tie {b s y u v : ℝ} (hb : 2 ≤ b) (hu : 0 ≤ u) (hv : u ≤ v)
    (_hy : 0 ≤ y) (hs : b*y ≤ s) (hm : s+v ≤ 1) :
    f (y*(s+v-y))-f (y*(s+u-y)) ≤
      separate b (s+v) (min v y) - separate b (s+u) (min u y) := by
  rcases le_total v y with h|h
  · rw [min_eq_left h,min_eq_left (hv.trans h)]
    exact min_change hb hu hv h hs hm
  rw [min_eq_right h]
  rcases le_total y u with h'|h'
  · rw [min_eq_right h']
    unfold separate; linarith
  rw [min_eq_left h']
  have h0 := min_change hb hu h' le_rfl hs (by linarith)
  unfold separate at *
  linarith

variable {ι : Type} [DecidableEq ι] {P : Finset ι} {a b : ι → ℝ}

def low (P : Finset ι) (a : ι → ℝ) :=
  if hp : P.Nonempty then P.inf' hp a else 0

def sepVal (P : Finset ι) (a : ι → ℝ) :=
  separate ((P.card:ℝ)-1) (∑ j ∈ P, a j) (low P a)

omit [DecidableEq ι] in
theorem low_spec (hP : P.Nonempty) (a : ι → ℝ) :
    (∃ i ∈ P, a i = low P a) ∧ ∀ i ∈ P, low P a ≤ a i := by
  rw [low,dite_eq_left hP]
  exact ⟨by obtain ⟨i,hi,e⟩ := exists_min_image P a hP
            exact ⟨i,hi,(le_inf' _ _ e).antisymm (inf'_le _ hi)⟩,
    fun _ hi => inf'_le _ hi⟩

omit [DecidableEq ι] in
theorem low_eq {x : ℝ} (hx : ∀ j ∈ P, x ≤ a j) (he : ∃ j ∈ P, a j = x) :
    low P a = x := by
  obtain ⟨i,hi,rfl⟩ := he
  have h := low_spec (show P.Nonempty from ⟨i,hi⟩) a
  obtain ⟨j,hj,hj'⟩ := h.1
  exact (h.2 i hi).antisymm (hj' ▸ hx j hj)

theorem low_erase {i j : ι} (hi : i ∈ P) (hj : j ∈ P.erase i)
    (hm : ∀ k ∈ P.erase i, a j ≤ a k) : low P a = min (a i) (a j) := by
  apply low_eq
  · intro k hk
    by_cases e : k = i
    · rw [e]; exact min_le_left ..
    exact (min_le_right ..).trans (hm k (mem_erase.mpr ⟨e,hk⟩))
  rcases le_total (a i) (a j) with h|h
  · exact ⟨i,hi,(min_eq_left h).symm⟩
  exact ⟨j,mem_of_mem_erase hj,(min_eq_right h).symm⟩

theorem sep_nonneg (hr : 3 ≤ P.card) (h : Valid P a) : 0 ≤ sepVal P a := by
  have hh := low_spec (card_pos.mp (by omega : 0 < P.card)) a
  obtain ⟨i,hi,he⟩ := hh.1
  have hp : (3:ℝ) ≤ P.card := by exact_mod_cast hr
  have h0 := h.nn i hi
  have hm := sum_le_sum (s:=P) hh.2
  rw [sum_const,nsmul_eq_mul,← he] at hm
  have hx : ((P.card:ℝ)-1)*(a i)^2 ≤ a i*((∑ j ∈ P,a j)-a i) := by
    nlinarith [mul_le_mul_of_nonneg_left hm h0]
  have hd := det_domain h hi
  rw [detAt,sum_erase_eq_sub hi] at hd
  have h1 : ((P.card:ℝ)-1)*(a i)^2 ∈ Set.Icc (0:ℝ) (1/4) :=
    ⟨mul_nonneg (by linarith) (sq_nonneg _),hx.trans hd.2⟩
  have h2 := f_mono (Set.left_mem_Icc.mpr (by norm_num)) h1 h1.1
  rw [f_zero] at h2
  unfold sepVal separate
  rw [← he]
  exact sub_nonneg.mpr ((mul_le_of_le_one_left h2
    ((div_le_one (by linarith)).mpr (by linarith))).trans (f_mono h1 hd hx))

theorem sep_drop {g : ℝ} (hr : 3 ≤ P.card) (h : Decrease P a b g) :
    g ≤ sepVal P a - sepVal P b := by
  obtain ⟨i,hi,hp,hb,hle,hj⟩ := h.single
  have hn : (P.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  obtain ⟨j,hj',hm⟩ := exists_min_image _ a hn
  have hh (k) (hk : k ∈ P.erase i) := (hj k hk).1
  have hu := sum_le_sum (s:=P.erase i) hm
  rw [sum_const,card_erase_of_mem hi,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ P.card),
    Nat.cast_one] at hu
  have h3 : (3:ℝ) ≤ P.card := by exact_mod_cast hr
  have ht : (∑ k ∈ P.erase i, a k)+a i ≤ 1 := by
    rw [sum_erase_add _ _ hi]; exact h.start.norm
  have h' := across_tie (by linarith : 2 ≤ (P.card:ℝ)-1) hb hle
    (h.start.nn j (mem_of_mem_erase hj')) hu ht
  have he : low P b = min (b i) (b j) := low_erase hi hj'
    (fun k hk => by rw [hh j hj',hh k hk]; exact hm k hk)
  have hg := (hj j hj').2
  rw [partyS,partyS,← sub_mul,sum_erase_eq_sub (mem_of_mem_erase hj'),
    sum_erase_eq_sub (mem_of_mem_erase hj')] at hg
  have hs : (∑ k ∈ P,b k) = (∑ k ∈ P.erase i, a k)+b i := by
    rw [← sum_erase_add _ b hi,sum_congr rfl hh]
  have he' := (sum_erase_add _ a hi).symm
  rw [hs,he',hh j hj'] at hg
  unfold sepVal
  rw [low_erase hi hj' hm,he,hh j hj',hs,he']
  exact (le_of_mul_le_mul_right hg log_two_pos).trans h'

theorem unequal_upper {g : ℝ} (hr : 3 ≤ P.card) (h : Schedule P a b g) :
    g ≤ sepVal P a := by
  induction h with
  | stop hv => exact sep_nonneg hr hv
  | step hd _ ih => linarith [sep_drop hr hd]

end
end S7
