module

public import S7.Flatten
public import S7.Invariant
public import S7.SymmetricGrid

/-! Exact optimality of separate coordinate decreases, including x = 0.
No relabelling of an asymmetric state is used. -/
@[expose] public section
namespace S7
open Finset Real Filter
noncomputable section

theorem unequal_optimal {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℝ}
    (h : Valid (range (b+1)) a) :
    IsLUB {g | ∃ c, Schedule (range (b+1)) a c g} (sepVal (range (b+1)) a) := by
  let P := range (b+1)
  have h3 : 3 ≤ P.card := by simp [P]; omega
  constructor
  · rintro _ ⟨_,hs⟩; exact unequal_upper h3 hs
  intro R hR
  obtain ⟨⟨j,hj,hx⟩,hm⟩ := low_spec (card_pos.mp (by omega : 0 < P.card)) a
  rw [← hx] at hm
  have hh := sum_le_sum (s:=P) hm
  have hc : (P.card:ℝ) = (b:ℝ)+1 := by simp [P]
  rw [sum_const,nsmul_eq_mul,hc] at hh
  change sepVal P a ≤ R
  unfold sepVal
  rw [← hx,hc,add_sub_cancel_right]
  rcases (h.nn j hj).eq_or_lt with hz|hp
  · simp [separate,← hz]
    exact hR (a:=0) ⟨a,Schedule.stop h⟩
  obtain ⟨c,hs,he⟩ := level_minimum h hj hm
  have hv : Valid P c := by
    constructor
    · intro k hk; rw [he k hk]; exact hp.le
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,hc]
    exact hh.trans h.norm
  let u := fun _ : ℕ => a j
  have h0 : Decrease P c u 0 := by
    refine ⟨hv,j,hj,by rw [he j hj]; exact hp,hp.le,(he j hj).ge,fun k hk => ?_⟩
    refine ⟨(he k (mem_of_mem_erase hk)).symm,?_⟩
    have hu : SamePairs P c u := fun i hi l hl _ => by rw [he i hi,he l hl]
    rw [pairs_party hu (mem_of_mem_erase hk),sub_self,zero_mul]
  have eq : separate b (∑ i ∈ P,a i) (a j) =
      localBits P a j - localBits P c j + equalValue b (a j) := by
    have hj' : localBits P c j = f (b*(a j)^2) := by
      rw [localBits,detAt,he j hj,sum_erase_eq_sub hj,he j hj,sum_congr rfl he,
        sum_const,nsmul_eq_mul,hc]
      ring_nf
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    rw [hj',localBits,detAt,sum_erase_eq_sub hj,separate,equalValue]
    field_simp
    ring
  rw [eq]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add (height_limit hb (a j)))
    tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 2] with q hq
  obtain ⟨v,g,hg,hg'⟩ := any_grid hb hq hp (hh.trans h.norm)
  have ht : Schedule P c v g := by simpa using Schedule.step h0 hg
  exact (add_le_add (le_refl _) hg').trans (hR ⟨v,schedule_append hs ht⟩)

end
end S7
