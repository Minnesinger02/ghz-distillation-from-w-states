module

public import S7.Unequal

/-! A party with minimum weight remains a minimizing receiver as the
larger coordinates are reduced to that level. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {ι : Type} [DecidableEq ι] {a b : ι → ℝ} {P : Finset ι}

def localBits (P : Finset ι) (a : ι → ℝ) (j : ι) := f (detAt P a j)

theorem min_is_receiver (h : Valid P a) (h' : Valid P b) {i j : ι}
    (hi : i ∈ P) (hj : j ∈ P.erase i) (hm : ∀ k ∈ P, a j ≤ a k)
    (hc : ∀ k ∈ P.erase i, b k = a k) (hp : 0 < a i) (hl : b i ≤ a i) :
    Decrease P a b (localBits P a j-localBits P b j) := by
  have he (k) (hk : k ∈ P.erase i) :
      localBits P b k = f (a k*((∑ l ∈ P,a l)-a k-(a i-b i))) := by
    unfold localBits detAt
    rw [sum_erase_eq_sub (mem_of_mem_erase hk),hc k hk,← sum_erase_add _ b hi,
      sum_congr rfl hc,sum_erase_eq_sub hi]
    ring_nf
  have he' (k) (hk : k ∈ P.erase i) :
      localBits P a k = f (a k*((∑ l ∈ P,a l)-a k)) := by
    rw [localBits,detAt,sum_erase_eq_sub (mem_of_mem_erase hk)]
  refine ⟨h,i,hi,hp,h'.nn i hi,hl,fun k hk => ⟨hc k hk,?_⟩⟩
  change _ ≤ localBits P a k*log 2-localBits P b k*log 2
  rw [← sub_mul,he j hj,he k hk,he' j hj,he' k hk]
  refine mul_le_mul_of_nonneg_right (smaller_gain (h.nn j (mem_of_mem_erase hj))
    (hm k (mem_of_mem_erase hk)) (sub_nonneg.mpr hl) ?_ h.norm) log_two_pos.le
  have hi' := single_le_sum (f:=a) (fun l hl => h.nn l (mem_of_mem_erase hl)) hk
  rw [sum_erase_eq_sub hi] at hi'
  linarith [h'.nn i hi]

def adjust (a : ι → ℝ) (x : ℝ) (S : Finset ι) (k : ι) := if k ∈ S then a k else x

theorem level_minimum (h : Valid P a) {j : ι} (hj : j ∈ P) (hm : ∀ k ∈ P, a j ≤ a k) :
    ∃ c, Schedule P a c (localBits P a j-localBits P c j) ∧ (∀ k ∈ P, c k = a j) := by
  let v := fun S : Finset ι => fun k => if k ∈ P then adjust a (a j) S k else a k
  have hm' (S : Finset ι) (k) (hk : k ∈ P) : a j ≤ v S k ∧ v S k ≤ a k := by
    simp only [v,ite_eq_left hk,adjust]
    split <;> exact ⟨by first | exact hm k hk | exact le_rfl,by first | exact hm k hk | exact le_rfl⟩
  have hv (S) : Valid P (v S) :=
    ⟨fun k hk => (h.nn j hj).trans (hm' S k hk).1,
      (sum_le_sum (fun k hk => (hm' S k hk).2)).trans h.norm⟩
  have he (S) : v S j = a j := by simp [v,hj,adjust]
  have hs (S : Finset ι) (hS : S ⊆ P.erase j) :
      Schedule P (v S) (v ∅) (localBits P (v S) j-localBits P (v ∅) j) := by
    induction S using Finset.induction_on with
    | empty => rw [sub_self]; exact .stop (hv _)
    | @insert i S hi ih =>
      have hi' := mem_erase.mp (hS (mem_insert_self i S))
      have h0 := ih (fun _ h => hS (mem_insert_of_mem h))
      have eq (k) (hk : k ≠ i) : v S k = v (insert i S) k := by simp [v,adjust,hk]
      have ea : v (insert i S) i = a i := by simp [v,hi'.2,adjust]
      have eb : v S i = a j := by simp [v,hi'.2,adjust,hi]
      rcases (hm i hi'.2).eq_or_lt with e|e
      · have ee : v (insert i S) = v S := by
          funext k
          by_cases hk : k = i
          · rw [hk,ea,eb,e]
          exact (eq k hk).symm
        rwa [ee]
      have hd := min_is_receiver (hv (insert i S)) (hv S) hi'.2
        (mem_erase.mpr ⟨hi'.1.symm,hj⟩) (fun k hk => by rw [he]; exact (hm' _ k hk).1)
        (fun k hk => eq k (mem_erase.mp hk).1)
        (by rw [ea]; exact (h.nn j hj).trans_lt e) (by rw [ea,eb]; exact e.le)
      simpa only [sub_add_sub_cancel] using Schedule.step hd h0
  have ha : v (P.erase j) = a := by
    funext k; by_cases e : k = j
    · rw [e,he]
    by_cases hk : k ∈ P <;> simp [v,adjust,e,hk]
  have hh := hs _ (Subset.refl _)
  rw [ha] at hh
  exact ⟨v ∅,hh,fun k hk => by simp [v,adjust,hk]⟩

end
end S7
