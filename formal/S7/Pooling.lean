module

public import S7.Senders

/-! A fixed list with one common physical sender. The rate criterion
takes a minimum after summing over the list. Rates in this module are
in nats per repetition of the entire list. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section
variable {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]
    {a b : U → ι → ℝ} {i : ι} {r : ℕ}

def repeatList (a : U → ι → ℝ) (N : ℕ) := fun u : U × Fin N => a u.1

omit [DecidableEq U] in
theorem repeated_sum (N : ℕ) (f : U → ℝ) :
    ∑ u : U × Fin N, f u.1 = N*∑ t, f t := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

theorem pooled_round [Nonempty U] (R : Receivers i r) (hr : 0 < r)
    (h : ∀ t, WeakMove i (a t) (b t)) {g y : ℝ} (hy : y < g)
    (hg : ∀ j, j ≠ i → g ≤ ∑ t, (partyS univ (a t) j-partyS univ (b t) j)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N*y ≤ (m:ℝ)*log 2 ∧
      RoundAchieves (repeatList a N) (repeatList b N) r m (e N) := by
  choose F hF using fun j t => weak_flags (h t) (R.other j)
  obtain ⟨V,hV⟩ := list_moment (fun t j => F j t)
  let d := max 0 ((g+y)/2/log 2)
  have hd : 0 ≤ d := le_max_left _ _
  have hd' : d = 0 ∨ d < g/log 2 := by
    rcases le_total ((g+y)/2/log 2) 0 with ht|ht
    · exact Or.inl (max_eq_left ht)
    exact Or.inr ((max_eq_right ht).trans_lt (div_lt_div_of_pos_right (by linarith) log_two_pos))
  obtain ⟨e,he,hs⟩ := step_guarantee r ((Fintype.card U:ℝ)*V) hd hd'
  have hdy : 0 < d*log 2-y := by
    have hh := (div_le_iff₀ log_two_pos).mp (le_max_right 0 ((g+y)/2/log 2))
    unfold d; linarith
  let j := R.sites ⟨0,hr⟩
  have hu : g ≤ (Fintype.card U:ℝ)*log 2 := by
    refine (hg j (R.other _)).trans ?_
    have hh (t : U) : partyS univ (a t) j-partyS univ (b t) j ≤ log 2 :=
      (sub_le_self _ (entropy_range (weak_valid (h t)) (mem_univ _)).1).trans
        (entropy_range (h t).ha (mem_univ _)).2
    exact (sum_le_sum (s:=univ) fun t _ => hh t).trans_eq (by simp)
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (log 2/(d*log 2-y)))] with N hN hN'
  refine ⟨⌊(N:ℝ)*d⌋₊,?_,?_⟩
  · linarith only [(div_le_iff₀ hdy).mp hN',
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((N:ℝ)*d)) log_two_pos]
  let G := fun k (u : U × Fin N) => F k u.1
  let W := fun u : U × Fin N => h u.1
  let hf := fun k (u : U × Fin N) => hF k u.1
  let I := wInput R W G hf
  have hh : (N:ℝ)*(g/log 2)*log 2 = N*g := by rw [mul_assoc,div_mul_cancel₀ _ log_two_pos.ne']
  refine execute_code R W G hf (hs N hN I (fun k => ∑ t, chiNat (G k t)) ?_ ?_ ?_ ?_)
  · simp only [Bit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    exact le_self_pow₀ (by norm_num) (mul_pos Fintype.card_pos hN).ne'
  · rw [hh]
    simp only [Bit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
      log_pow,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)).trans_eq (by ring)
  · intro k
    rw [hh,repeated_sum N (fun t => chiNat (F k t))]
    simp only [(hF k _).credit]
    exact mul_le_mul_of_nonneg_left (hg _ (R.other k)) (Nat.cast_nonneg N)
  intro k
  rw [tensor_moment]
  refine (sum_le_sum (s:=univ) fun t _ => hV t.1 k).trans_eq ?_
  simp [mul_assoc,mul_left_comm]

end
end S7
