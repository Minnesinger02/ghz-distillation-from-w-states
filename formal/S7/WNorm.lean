module

public import S7.Rates
public import Mathlib.Topology.Order.Compact

/-! The weighted injective norm of a W tensor, Section 8.
We maximize the squared ratio on a box by two elementary comparisons,
then pass to zero vacuum coordinates by continuity. -/
@[expose] public section
namespace S7
open Finset Set Real Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ratio_coord {u b L x : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hL : 1 < L)
    (hx : x ∈ Icc (0:ℝ) L)
    (h : ∀ y ∈ Icc (0:ℝ) L, (u+y)^2 * (b+x^2) ≤ (u+x)^2 * (b+y^2)) :
    0 < x ∧ x*u ≤ b ∧ (x < L → b ≤ x*u) := by
  have ident (a d : ℝ) :
      (u+d)^2 * (b+a^2) - (u+a)^2 * (b+d^2) =
        (d-a)*((u+a)*(b-d*u) + (u+d)*(b-a*u)) := by ring
  have lo (hxl : x < L) : b ≤ x*u := by
    by_contra! hc
    obtain ⟨y,hy,hy',hyu⟩ : ∃ y, x < y ∧ y ≤ L ∧ y*u ≤ b := by
      rcases hu.eq_or_lt with h0|h0
      · exact ⟨L,hxl,le_rfl,by rw [← h0,mul_zero]; exact hb.le⟩
      exact ⟨min L (b/u),lt_min hxl ((lt_div_iff₀ h0).mpr hc),min_le_left ..,
        (le_div_iff₀ h0).mp (min_le_right ..)⟩
    have hy0 := hx.1.trans_lt hy
    have pos := mul_pos (sub_pos.mpr hy) (add_pos_of_nonneg_of_pos
      (mul_nonneg (add_nonneg hu hx.1) (sub_nonneg.mpr hyu))
      (mul_pos (add_pos_of_nonneg_of_pos hu hy0) (sub_pos.mpr hc)))
    rw [← ident] at pos
    exact (not_lt.mpr (h y ⟨hy0.le,hy'⟩)) (sub_pos.mp pos)
  have hx0 : 0 < x := by
    rcases hx.1.eq_or_lt with hx0|hx0
    · have := lo (by linarith)
      rw [← hx0,zero_mul] at this
      exact (hb.not_ge this).elim
    exact hx0
  refine ⟨hx0,?_,lo⟩
  by_contra! hc
  have hu' : 0 < u := pos_of_mul_pos_right (hb.trans hc) hx0.le
  let y := b/u
  have hy : y < x := (div_lt_iff₀ hu').mpr hc
  have hy0 : 0 < y := div_pos hb hu'
  have he : y*u = b := div_mul_cancel₀ _ hu'.ne'
  have pos := mul_pos (sub_pos.mpr hy) (mul_pos (add_pos hu' hy0) (sub_pos.mpr hc))
  have e := h y ⟨hy0.le,hy.le.trans hx.2⟩
  rw [← sub_nonpos,ident,he,sub_self,mul_zero,zero_add] at e
  linarith only [pos,e]

def wRatio (b : ℝ) (x : ι → ℝ) :=
  (∑ i, x i)^2 / ∏ i, (b+(x i)^2)

theorem ratio_optimal {b L : ℝ} (hb : 0 < b) (hL : 1 < L)
    (x : ι → ℝ) (hx : x ∈ Icc (fun _ : ι => (0:ℝ)) (fun _ => L))
    (h : ∀ y ∈ Icc (fun _ : ι => (0:ℝ)) (fun _ => L), wRatio b y ≤ wRatio b x) (i : ι) :
    0 < x i ∧ x i*((∑ j, x j)-x i) ≤ b ∧ (x i < L → b ≤ x i*((∑ j, x j)-x i)) := by
  have e := sum_erase_eq_sub (s:=univ) (f:=x) (mem_univ i)
  rw [← e]
  apply ratio_coord hb (sum_nonneg fun j _ => hx.1 j) hL ⟨hx.1 i,hx.2 i⟩
  intro y hy
  let z := Function.update x i y
  have hz : z ∈ Icc (fun _ : ι => (0:ℝ)) (fun _ => L) := by
    constructor <;> intro j <;> by_cases hj : j = i
    · simpa [z,hj] using hy.1
    · simpa [z,hj] using hx.1 j
    · simpa [z,hj] using hy.2
    · simpa [z,hj] using hx.2 j
  have eq : ∀ j ∈ univ.erase i, z j = x j :=
    fun j hj => Function.update_of_ne (mem_erase.mp hj).1 ..
  have h1 := h z hz
  unfold wRatio at h1
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ x (mem_univ i),
    ← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => b+(x j)^2) (mem_univ i),
    sum_congr rfl eq, prod_congr rfl (show ∀ j ∈ univ.erase i,
      b+z j^2 = b+x j^2 from fun j hj => by rw [eq j hj]),
    show z i = y from Function.update_self ..] at h1
  have hprod : 0 < ∏ j ∈ univ.erase i, (b+x j^2) := prod_pos fun j _ => by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, ← mul_assoc,
    mul_right_comm, mul_right_comm _ (∏ j ∈ univ.erase i, (b+x j^2))] at h1
  exact le_of_mul_le_mul_right h1 hprod

theorem ratio_max (hr : 3 ≤ Fintype.card ι) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    wRatio ((Fintype.card ι:ℝ)-1) t ≤ wRatio ((Fintype.card ι:ℝ)-1) (fun _ : ι => 1) := by
  let b := (Fintype.card ι:ℝ)-1
  let L := 2 + ∑ i, t i
  have hb : 0 < b := by
    have h3 : (3:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
    unfold b
    linarith
  have hL : 1 < L := by
    unfold L
    linarith [sum_nonneg (s:=univ) (f:=t) fun i _ => ht i]
  let B := Set.Icc (fun _ : ι => (0:ℝ)) (fun _ => L)
  have htB : t ∈ B := ⟨ht,fun i => by
    change t i ≤ 2 + ∑ i, t i
    linarith [single_le_sum (f:=t) (fun j _ => ht j) (mem_univ i)]⟩
  have hc : Continuous (wRatio (ι:=ι) b) := by
    unfold wRatio
    exact (by fun_prop : Continuous fun x : ι → ℝ => (∑ i, x i)^2).div
      (by fun_prop) (fun x => ne_of_gt (prod_pos fun i _ => by positivity))
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (show B.Nonempty from ⟨t,htB⟩) hc.continuousOn
  have he := ratio_optimal hb hL v hv (fun _ hy => hm hy)
  have hle (i j : ι) : v j ≤ v i := by
    by_contra! hij
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨(ne_of_apply_ne v hij.ne).symm,mem_univ _⟩
    have hp : 0 < ((univ.erase i).erase j).card := by
      rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ]
      omega
    have hsum := sum_pos (f:=v) (fun k _ => (he k).1) (card_pos.mp hp)
    rw [sum_erase_eq_sub hj, sum_erase_eq_sub (mem_univ i)] at hsum
    have hi := (he i).2.2 (hij.trans_le (hv.2 j))
    linarith only [mul_pos (sub_pos.mpr hij) hsum,hi,(he j).2.1]
  have hv1 : v = fun _ => 1 := by
    funext i
    have hs : ∑ j, v j = (Fintype.card ι:ℝ)*v i := by
      rw [sum_congr rfl (show ∀ j ∈ Finset.univ, v j = v i from fun j _ =>
        (hle i j).antisymm (hle j i)),sum_const,card_univ,nsmul_eq_mul]
    obtain ⟨hi,hu,hl⟩ := he i
    rw [hs,show v i * ((Fintype.card ι:ℝ)*v i - v i) = b * v i^2 by unfold b; ring] at hu hl
    have hx : v i ≤ 1 := by nlinarith [le_of_mul_le_mul_left (hu.trans_eq (mul_one b).symm) hb]
    have hx' := le_of_mul_le_mul_left ((mul_one b).le.trans (hl (hx.trans_lt hL))) hb
    nlinarith
  simpa [hv1] using hm htB

def oneAmp (x y : ι → ℝ) := ∑ i, y i * ∏ j ∈ univ.erase i, x j

def rowMix (r a b : ℝ) := ((r-1)*a+b)/r

theorem one_positive (hr : 3 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 ≤ y i) :
    oneAmp x y ^ 2 ≤ (Fintype.card ι:ℝ)^2 *
      ∏ i, rowMix (Fintype.card ι) (x i^2) (y i^2) := by
  let r := (Fintype.card ι:ℝ)
  let t := fun i => y i / x i
  have h3 : 3 ≤ r := by unfold r; exact_mod_cast hr
  have hr' : 0 < r := by linarith
  have eq : oneAmp x y = (∑ i, t i)*(∏ j, x j) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_prod_erase _ x (mem_univ i),← mul_assoc,div_mul_cancel₀ _ (hx i).ne']
  have he (i : ι) : rowMix r (x i^2) (y i^2) = (r-1+t i^2)*x i^2/r := by
    unfold rowMix t
    rw [add_mul,div_pow,div_mul_cancel₀ _ (by have := hx i; positivity)]
  have hh := ratio_max hr t (fun i => div_nonneg (hy i) (hx i).le)
  simp only [wRatio,one_pow,sub_add_cancel,sum_const,card_univ,nsmul_eq_mul,mul_one,
    prod_const] at hh
  have hb : 0 < r-1 := by linarith
  have hp : 0 < ∏ i, (r-1+t i^2) := prod_pos fun i _ => by positivity
  rw [div_le_div_iff₀ hp (pow_pos hr' _)] at hh
  change _ ≤ r^2 * ∏ i, rowMix r _ _
  simp_rw [eq,he]
  rw [prod_div_distrib,prod_mul_distrib,Finset.prod_pow,prod_const,card_univ,mul_pow,
    ← mul_div_assoc,le_div_iff₀ (pow_pos hr' _),mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem one_bound (hr : 3 ≤ Fintype.card ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    oneAmp x y ^ 2 ≤ (Fintype.card ι:ℝ)^2 *
      ∏ i, rowMix (Fintype.card ι) (x i^2) (y i^2) := by
  let f := fun e : ℝ => oneAmp (fun i => x i+e) y ^ 2
  let g := fun e : ℝ => (Fintype.card ι:ℝ)^2 *
      ∏ i, rowMix (Fintype.card ι) ((x i+e)^2) (y i^2)
  have hf : Continuous f := by unfold f oneAmp; fun_prop
  have hg : Continuous g := by unfold g rowMix; fun_prop
  have h : f 0 ≤ g 0 := by
    refine le_of_tendsto_of_tendsto (hf.continuousWithinAt (s:=Ioi 0))
      (hg.continuousWithinAt (s:=Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact one_positive hr _ _ (fun i => add_pos_of_nonneg_of_pos (hx i) he) hy
  simpa [f,g] using h

end
end S7
