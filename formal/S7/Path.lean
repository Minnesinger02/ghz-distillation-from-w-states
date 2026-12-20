module

public import S7.Symmetric

/-! Single-coordinate paths. One step can claim no more than the loss of
each receiver, in bits. The potential is measured in nats. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {P : Finset ι} {a c : ι → ℝ}

structure Valid (P : Finset ι) (a : ι → ℝ) : Prop where
  nn : ∀ j ∈ P, 0 ≤ a j
  norm : ∑ j ∈ P, a j ≤ 1

structure Decrease (P : Finset ι) (a c : ι → ℝ) (g : ℝ) : Prop where
  start : Valid P a
  single : ∃ i ∈ P, 0 < a i ∧ 0 ≤ c i ∧ c i ≤ a i ∧
    ∀ j ∈ P.erase i, c j = a j ∧ g * log 2 ≤ partyS P a j - partyS P c j

theorem decrease_drop {g : ℝ} (hr : 2 ≤ P.card) (h : Decrease P a c g) :
    g * log 2 ≤ potential P a - potential P c := by
  obtain ⟨i,hi,hp,hc,hle,hj⟩ := h.single
  have hg : c i / a i ≤ 1 := (div_le_one hp).mpr hle
  have hm : a i * (c i / a i) = c i := mul_div_cancel₀ _ hp.ne'
  have hh := receiver_potential hi hr a ({()} : Finset Unit) (fun _ => 1)
    (fun _ => 1) (fun _ => c i/a i) (fun _ => c) h.start.nn h.start.norm
    (by simp) (by simp) (by simp) (fun _ _ => div_nonneg hc hp.le)
    (by
      intro _ _
      rw [hm,mul_one]
      exact (add_le_add_left hle _).trans (by rw [add_sum_erase _ _ hi]; exact h.start.norm))
    (by simp) (by simpa using hg) (by simp [hm])
    (fun _ _ j hj' => by simpa using (hj j hj').1)
  simp only [sum_singleton,one_mul,← sum_sub_distrib] at hh
  have hsum := (sum_le_sum (s:=P.erase i) (fun j hj' => (hj j hj').2)).trans hh
  have h2 : (2:ℝ) ≤ P.card := by exact_mod_cast hr
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),
    Nat.cast_one] at hsum
  exact le_of_mul_le_mul_left hsum (by linarith)

/-- Finite schedules with explicit residual coordinates and accumulated yield. -/
inductive Schedule (P : Finset ι) : (ι → ℝ) → (ι → ℝ) → ℝ → Prop where
  | stop {a : ι → ℝ} : Valid P a → Schedule P a a 0
  | step {a b c : ι → ℝ} {g y : ℝ} : Decrease P a b g → Schedule P b c y → Schedule P a c (g+y)

theorem schedule_append {b : ι → ℝ} {g y : ℝ} (h : Schedule P a b g)
    (h' : Schedule P b c y) : Schedule P a c (g+y) := by
  induction h with
  | stop _ => rwa [zero_add]
  | step h _ ih => rw [add_assoc]; exact .step h (ih h')

theorem schedule_bound {g : ℝ} (hr : 2 ≤ P.card) (h : Schedule P a c g) :
    g * log 2 ≤ potential P a := by
  induction h with
  | stop hv => rw [zero_mul]; exact potential_nonneg hr hv.nn hv.norm
  | step hd _ ih => linarith [decrease_drop hr hd]

theorem schedule_W {g : ℝ} (hr : 2 ≤ P.card)
    (h : Schedule P (fun _ => 1/(P.card:ℝ)) c g) : g ≤ rate P.card := by
  have h' := schedule_bound hr h
  rw [potential_W hr] at h'
  exact le_of_mul_le_mul_right h' log_two_pos

theorem schedule_range (v : ℕ → ι → ℝ) (g : ℕ → ℝ) {n : ℕ}
    (h : ∀ i ∈ range n, Decrease P (v i) (v (i+1)) (g i))
    (h0 : Valid P (v 0)) : Schedule P (v 0) (v n) (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simp only [range_zero,sum_empty]; exact .stop h0
  | succ n ih =>
    have hn := h n (by simp)
    have hv : Valid P (v (n+1)) := by
      obtain ⟨i,hi,_,hc,hle,hj⟩ := hn.single
      constructor
      · intro j hmem
        by_cases he : j = i
        · exact he.symm ▸ hc
        rw [(hj j (mem_erase.mpr ⟨he,hmem⟩)).1]
        exact hn.start.nn j hmem
      · refine le_trans (sum_le_sum ?_) hn.start.norm
        intro j hj'
        by_cases he : j = i
        · exact he.symm ▸ hle
        exact (hj j (mem_erase.mpr ⟨he,hj'⟩)).1.le
    rw [sum_range_succ]
    have hy : Schedule P (v n) (v (n+1)) (g n) := by
      simpa using Schedule.step hn (Schedule.stop hv)
    exact schedule_append (ih fun i hi => h i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))) hy

end
end S7
