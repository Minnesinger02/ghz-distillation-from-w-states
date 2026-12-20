module

public import S7.Receiver

/-! Representative independence in W coordinates from equality of pair
products. This includes all supports of size at most two. -/
@[expose] public section
namespace S7
open Finset Real MeasureTheory
noncomputable section
variable {ι : Type*} [DecidableEq ι] {P : Finset ι} {i : ι} {a b : ι → ℝ}

def SamePairs (P : Finset ι) (a b : ι → ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → a i * a j = b i * b j

theorem pairs_of_cuts (hs : ∀ i ∈ P, detAt P a i = detAt P b i)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      (a i+a j)*((∑ k ∈ P, a k)-a i-a j) =
      (b i+b j)*((∑ k ∈ P, b k)-b i-b j)) : SamePairs P a b := by
  intro i hi j hj he
  have h := hs i hi
  have h' := hs j hj
  rw [detAt,detAt,sum_erase_eq_sub hi,sum_erase_eq_sub hi] at h
  rw [detAt,detAt,sum_erase_eq_sub hj,sum_erase_eq_sub hj] at h'
  linear_combination h/2 + h'/2 - (hd i hi j hj he)/2

theorem pairs_party (h : SamePairs P a b) (hi : i ∈ P) :
    partyS P a i = partyS P b i := by
  have he : a i * ∑ j ∈ P.erase i, a j = b i * ∑ j ∈ P.erase i, b j := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j hj => h i hi j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm
  rw [partyS,partyS,he]

theorem sparse_U (hi : i ∈ P) (h : Valid P a)
    (hs : ∀ j ∈ P.erase i, ∀ k ∈ P.erase i, j ≠ k → a j*a k = 0) :
    heightU (P.erase i) a (a i) = 0 := by
  rw [(height_rep (fun j hj => h.nn j (mem_of_mem_erase hj)) (h.nn i hi)
    (by rw [add_sum_erase _ _ hi]; exact h.norm)).2]
  have he : ∀ t ∈ Set.Ioo (0:ℝ) 1, density (P.erase i) a (a i) 1 t = 0 := by
    intro t ht
    by_cases hm : ∃ j ∈ P.erase i, t < a j
    · obtain ⟨j,hj,hp⟩ := hm
      have hx : pool (P.erase i) a t = t := by
        unfold pool
        rw [sum_eq_single_of_mem j hj, min_eq_right hp.le]
        intro k hk hk'
        have hk0 := (mul_eq_zero.mp (hs k hk j hj hk')).resolve_right (ht.1.trans hp).ne'
        rw [hk0,min_eq_left ht.1.le]
      simp [density,shape,hx,div_self ht.1.ne',kernelK,innerK]
    push Not at hm
    have hz : moving (P.erase i) a t = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (hm j hj).not_gt
    simp [density,hz]
  simpa using (intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (f:=density (P.erase i) a (a i) 1) (g:=fun _ => (0:ℝ)) he)

theorem potential_invariant (hr : 2 ≤ P.card) (ha : Valid P a) (hb : Valid P b)
    (h : SamePairs P a b) : potential P a = potential P b := by
  by_cases hs : ∃ i ∈ P, ∀ j ∈ P.erase i, ∀ k ∈ P.erase i, j ≠ k → a j*a k = 0
  · obtain ⟨i,hi,hs⟩ := hs
    have hs' : ∀ j ∈ P.erase i, ∀ k ∈ P.erase i, j ≠ k → b j*b k = 0 := by
      intro j hj k hk hjk
      rw [← h j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) hjk,hs j hj k hk hjk]
    have h2 : (2:ℝ) ≤ P.card := by exact_mod_cast hr
    apply mul_left_cancel₀ (show (P.card:ℝ)-1 ≠ 0 by linarith)
    rw [potential_erase hi hr,potential_erase hi hr,sparse_U hi ha hs,sparse_U hi hb hs']
    exact congrArg (· - 0) (sum_congr rfl fun j hj => pairs_party h (mem_of_mem_erase hj))
  push Not at hs
  have he (i) (hi : i ∈ P) : a i = b i := by
    obtain ⟨j,hj,k,hk,hjk,hp⟩ := hs i hi
    have ej := mem_erase.mp hj
    have ek := mem_erase.mp hk
    have hc : a i^2 = b i^2 := by
      apply mul_right_cancel₀ hp
      calc
        _ = (a i*a j)*(a i*a k) := by ring
        _ = _ := by rw [h i hi j ej.2 ej.1.symm,h i hi k ek.2 ek.1.symm,h j ej.2 k ek.2 hjk]; ring
    nlinarith [ha.nn i hi,hb.nn i hi]
  have hu : totalOwn P a = totalOwn P b := by
    funext t
    have e1 : moving P a t = moving P b t := sum_congr rfl fun j hj => by rw [he j hj]
    have e2 : pool P a t = pool P b t := sum_congr rfl fun j hj => by rw [he j hj]
    rw [totalOwn,totalOwn,e1,e2]
  unfold potential commonJ
  rw [hu,sum_congr rfl (fun j hj => pairs_party h hj)]

end
end S7
