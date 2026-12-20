module

public import S7.Path

/-! Exact supremum of separate deterministic single-coordinate schedules.
This connects the finite minima in Step to the integrated potential. -/
@[expose] public section
namespace S7
open Finset Real Filter
noncomputable section

def level (b k : ℕ) (x d : ℝ) (j : ℕ) := if j % (b+1) < k then x-d else x

theorem level_mass {b k : ℕ} (hk : k ≤ b+1) (x d : ℝ) :
    ∑ j ∈ range (b+1), level b k x d j = ((b:ℝ)+1)*x-k*d := by
  have hf : (range (b+1)).filter (fun j => j < k) = range k := by
    ext j; simp only [mem_filter,mem_range]; omega
  have he (j) (hj : j ∈ range (b+1)) :
      level b k x d j = x - (if j < k then d else 0) := by
    rw [level,Nat.mod_eq_of_lt (mem_range.mp hj)]
    split <;> simp
  rw [sum_congr rfl he,sum_sub_distrib,← sum_filter,hf]
  simp

theorem level_valid {b k : ℕ} {x d : ℝ} (hk : k ≤ b+1)
    (hd : 0 < d) (hx : d < x) (hu : ((b:ℝ)+1)*x ≤ 1) :
    Valid (range (b+1)) (level b k x d) := by
  constructor
  · intro j _; unfold level; split <;> linarith
  rw [level_mass hk]
  exact (sub_le_self _ (by positivity)).trans hu

theorem level_loss {b k j : ℕ} (hk : k ≤ b) (hj : j ∈ receivers b k) (x d : ℝ) :
    level b (k+1) x d j = level b k x d j ∧
    loss b k j x d * log 2 = partyS (range (b+1)) (level b k x d) j -
      partyS (range (b+1)) (level b (k+1) x d) j := by
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have hm := Nat.mod_eq_of_lt (mem_range.mp hj')
  have he : j < k+1 ↔ j < k := by omega
  unfold partyS
  rw [sum_erase_eq_sub hj',sum_erase_eq_sub hj',level_mass (by omega),level_mass (by omega)]
  unfold level loss
  simp only [hm,he,Nat.cast_add,Nat.cast_one]
  refine ⟨trivial,?_⟩
  split <;> ring_nf

theorem schedule_sweep {b : ℕ} (hb : 2 ≤ b) {x d : ℝ}
    (hd : 0 < d) (hx : d < x) (hu : ((b:ℝ)+1)*x ≤ 1) :
    Schedule (range (b+1)) (fun _ => x) (fun _ => x-d) (sweepCredit hb x d) := by
  let g := fun k => (receivers b k).inf' (receivers_nonempty hb k)
    (fun j => loss b k j x d)
  have hh : ∀ k ∈ range (b+1), Decrease (range (b+1))
      (level b k x d) (level b (k+1) x d) (g k) := by
    intro k hk
    have hk' := mem_range.mp hk
    refine ⟨level_valid hk'.le hd hx hu,k,hk,?_,?_,?_,?_⟩
    · simp [level,Nat.mod_eq_of_lt hk']; linarith
    · simp [level,Nat.mod_eq_of_lt hk']; linarith
    · simp [level,Nat.mod_eq_of_lt hk']; linarith
    intro j hj
    obtain ⟨he,hs⟩ := level_loss (Nat.le_of_lt_succ hk') hj x d
    rw [← hs]
    exact ⟨he,mul_le_mul_of_nonneg_right (inf'_le _ (show j ∈ receivers b k from hj))
      log_two_pos.le⟩
  have h := schedule_range (fun k => level b k x d) g hh (level_valid (by omega) hd hx hu)
  have e0 : level b 0 x d = fun _ => x := by ext; simp [level]
  have e1 : level b (b+1) x d = fun _ => x-d := by
    funext j; exact ite_eq_left (Nat.mod_lt j (by omega))
  rw [e0,e1] at h
  exact h

theorem schedule_down {b q m : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (hm : q ≤ m)
    {d : ℝ} (hd : 0 < d) (hu : ((b:ℝ)+1)*((m:ℝ)*d) ≤ 1) :
    Schedule (range (b+1)) (fun _ => (m:ℝ)*d-d) (fun _ => (q:ℝ)*d-d)
      (∑ i ∈ Ico q m, sweepCredit hb ((i:ℝ)*d) d) := by
  have hx (i : ℕ) (hi : 2 ≤ i) : d < (i:ℝ)*d := by
    have h : 2 ≤ (i:ℝ) := by exact_mod_cast hi
    nlinarith
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty]
    refine Schedule.stop ⟨fun _ _ => sub_nonneg.mpr (hx q hq).le,?_⟩
    rw [sum_const,nsmul_eq_mul,card_range]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (b:ℝ) by positivity) hd.le]
  | succ m hm ih =>
    have hu' : ((b:ℝ)+1)*(m*d) ≤ 1 := by
      refine le_trans ?_ hu
      gcongr
      omega
    have hi := schedule_sweep hb hd (hx m (by omega)) hu'
    rw [sum_Ico_succ_top hm,add_comm _ (sweepCredit ..),Nat.cast_add,Nat.cast_one,
      show ((m:ℝ)+1)*d-d=m*d by ring]
    exact schedule_append hi (ih hu')

theorem grid_realized {b q m : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (hm : q ≤ m) :
    ∃ g c, credit hb q m ≤ g ∧
      Schedule (range (b+1)) (fun _ => 1/((b:ℝ)+1)) c g := by
  let x := 1/((b:ℝ)+1)
  let d := gridSize b m
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < d := by unfold d gridSize; positivity
  have he : (m:ℝ)*d = x := by unfold d gridSize x; field_simp
  have hx : d < x := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    nlinarith
  have hu : ((b:ℝ)+1)*x ≤ 1 := by unfold x; field_simp; exact le_rfl
  have h := schedule_down hb hq hm hd (by rw [he]; exact hu)
  rw [he] at h
  have hstart := schedule_sweep hb hd hx hu
  have hlt : (b:ℝ)*x^2 < 1/4 := by
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    unfold x
    field_simp
    nlinarith [sq_nonneg ((b:ℝ)-2)]
  have hnn : 0 ≤ sweepCredit hb x d := by
    simpa using sweep_credit_lower hb hd hx hlt le_rfl
      (c:=0) (by rw [zero_mul]; exact mul_nonneg (sub_nonneg.mpr hx.le) hd.le)
  exact ⟨_,_,le_add_of_nonneg_left hnn,schedule_append hstart h⟩

def scheduleRates (b : ℕ) : Set ℝ :=
  {g | ∃ c, Schedule (range (b+1)) (fun _ => 1/((b:ℝ)+1)) c g}

theorem grid_optimal {b : ℕ} (hb : 2 ≤ b) :
    IsLUB {g | ∃ q m, 2 ≤ q ∧ q ≤ m ∧ g = credit hb q m} (rate ((b:ℝ)+1)) ∧
    IsLUB (scheduleRates b) (rate ((b:ℝ)+1)) := by
  have hu : rate ((b:ℝ)+1) ∈ upperBounds (scheduleRates b) := by
    rintro g ⟨c,h⟩
    have h' := schedule_W (P:=range (b+1)) (c:=c) (g:=g)
      (by rw [card_range]; omega)
    simp only [card_range,Nat.cast_add,Nat.cast_one] at h'
    exact h' h
  have hl (R) (hR : R < rate ((b:ℝ)+1)) :
      ∃ q m, 2 ≤ q ∧ q ≤ m ∧ R < credit hb q m := by
    obtain ⟨q,hq,h⟩ := ((eventually_ge_atTop 2).and (eventually_above hb R hR)).exists
    exact ⟨q,q^2,hq,by nlinarith,h⟩
  constructor
  · constructor
    · rintro _ ⟨q,m,hq,hm,rfl⟩
      obtain ⟨g,c,hg,h⟩ := grid_realized hb hq hm
      exact hg.trans (hu (show g ∈ scheduleRates b from ⟨c,h⟩))
    intro R hR
    by_contra! h
    obtain ⟨q,m,hq,hm,hc⟩ := hl R h
    exact hc.not_ge (hR (a:=credit hb q m) ⟨q,m,hq,hm,rfl⟩)
  refine ⟨hu,?_⟩
  intro R hR
  by_contra! h
  obtain ⟨q,m,hq,hm,hc⟩ := hl R h
  obtain ⟨g,c,hg,h⟩ := grid_realized hb hq hm
  exact hc.not_ge (hg.trans (hR (show g ∈ scheduleRates b from ⟨c,h⟩)))

end
end S7
