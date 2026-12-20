module

public import S7.Rates
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-! Permutation averaging for sampling without replacement. Only the
two indicated positions need to be distinct, including in a partial bin. -/
@[expose] public section
namespace S7
open Finset Equiv
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ i, f i)/(Fintype.card α:ℝ)

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  have hp : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem avg_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ)
    {c : ℝ} (h : ∀ x, f x ≤ c) : avg f ≤ c :=
  (div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)).trans_eq
    (avg_const (α:=α) c)

theorem avg_choice {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ i, f i ≤ avg f := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i,(avg_const (α:=α) (f i)).symm.le.trans
    (div_le_div_of_nonneg_right (sum_le_sum hi) (Nat.cast_nonneg _))⟩

theorem sum_avg {α β : Type} [Fintype α] (s : Finset β) (f : α → β → ℝ) :
    (∑ j ∈ s, avg (fun i => f i j)) = avg (fun i => ∑ j ∈ s, f i j) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem preperm (f : Perm W → ℝ) (e : Perm W) :
    avg (fun σ => f (e.trans σ)) = avg f := by
  unfold avg
  rw [← (e.symm.equivCongr (Equiv.refl W)).sum_comp f]
  rfl

theorem perm_one (w : W) (f : W → ℝ) :
    avg (fun σ : Perm W => f (σ w)) = avg f := by
  have : Nonempty W := ⟨w⟩
  have he (u : W) : avg (fun σ : Perm W => f (σ u)) = avg (fun σ : Perm W => f (σ w)) := by
    simpa using preperm (fun σ => f (σ w)) (swap w u)
  have h := sum_avg univ (fun (σ : Perm W) (u : W) => f (σ u))
  have hperm (σ : Perm W) : ∑ u, f (σ u) = ∑ u, f u := Equiv.sum_comp σ f
  simp_rw [hperm,avg_const,he,sum_const,card_univ,nsmul_eq_mul] at h
  unfold avg at *
  have hp : 0 < (Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eq_div_iff hp.ne',mul_comm]
  exact h

theorem perm_pair {i j : W} (hne : i ≠ j) (f : W → W → ℝ)
    (hn : ∀ x y, 0 ≤ f x y) {δ : ℝ} (hf : ∀ y, avg (fun x => f x y) ≤ δ) :
    avg (fun σ : Perm W => f (σ i) (σ j)) ≤ δ / (1-(Fintype.card W:ℝ)⁻¹) := by
  have h2 : (1:ℝ) < Fintype.card W := by
    exact_mod_cast (Fintype.one_lt_card_iff.mpr ⟨i,j,hne⟩)
  have hp : 0 < (Fintype.card W:ℝ) := by linarith
  have he (u : W) (hu : u ∈ univ.erase j) :
      avg (fun σ : Perm W => f (σ u) (σ j)) =
      avg (fun σ : Perm W => f (σ i) (σ j)) := by
    have hfix : swap i u j = j := swap_apply_of_ne_of_ne hne.symm (mem_erase.mp hu).1.symm
    simpa [hfix] using preperm (fun σ => f (σ i) (σ j)) (swap i u)
  have h := sum_avg (univ.erase j) (fun (σ : Perm W) (u : W) => f (σ u) (σ j))
  rw [sum_congr rfl he,sum_const,card_erase_of_mem (mem_univ j),card_univ,
    nsmul_eq_mul,Nat.cast_sub (by exact_mod_cast h2.le : 1 ≤ Fintype.card W),Nat.cast_one] at h
  have hb (σ : Perm W) : ∑ u ∈ univ.erase j, f (σ u) (σ j) ≤ δ*(Fintype.card W:ℝ) := by
    refine (sum_le_univ_sum_of_nonneg (fun _ => hn _ _)).trans ?_
    rw [Equiv.sum_comp σ (fun u => f u (σ j))]
    exact (div_le_iff₀ hp).mp (hf (σ j))
  have hg := h.le.trans (avg_le_const _ hb)
  rw [show 1-(Fintype.card W:ℝ)⁻¹ = ((Fintype.card W:ℝ)-1)/Fintype.card W by field_simp,
    div_div_eq_mul_div,le_div_iff₀ (by linarith),mul_comm]
  exact hg

end
end S7
