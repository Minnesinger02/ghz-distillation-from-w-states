module

public import S7.Circuit
public import S7.Secants
public import Mathlib.Data.Fin.Embedding

/-! A single credit in the deterministic schedule is implemented
on identical inputs, with a uniform one-copy variance bound. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i : ι} {r : ℕ}

omit [Fintype ι] in
theorem entropy_range {P : Finset ι} {a : ι → ℝ} (ha : Valid P a) {j : ι} (hj : j ∈ P) :
    0 ≤ partyS P a j ∧ partyS P a j ≤ log 2 := by
  have hn : 0 ≤ ∑ k ∈ P.erase j, a k :=
    sum_nonneg fun _ h => ha.nn _ (mem_erase.mp h).2
  have hu : a j + (∑ k ∈ P.erase j, a k) ≤ 1 := by rw [add_sum_erase _ _ hj]; exact ha.norm
  have ht := root_mem ⟨mul_nonneg (ha.nn j hj) hn,det_feasible (ha.nn j hj) hn hu⟩
  rw [partyS,f,bits,div_mul_cancel₀ _ log_two_pos.ne']
  exact ⟨binEntropy_nonneg ht.1 (by linarith [ht.2]),binEntropy_le_log_two⟩

def restSites (i : Fin (r+1)) : Receivers i r :=
  ⟨i.succAboveEmb,Fin.succAbove_ne _,fun _ h => Fin.exists_succAbove_eq h⟩

def copies (N : ℕ) (a : ι → ℝ) : Fin N → ι → ℝ := fun _ => a

theorem identical_round (R : Receivers i r) (hr : 0 < r) (h : WeakMove i a c)
    {g y : ℝ} (hy : 0 ≤ y) (hm : y = 0 ∨ y < g)
    (hg : ∀ j, j ≠ i → g*log 2 ≤ partyS univ a j-partyS univ c j) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℕ, 0 < N → RoundAchieves (copies N a) (copies N c) r ⌊N*y⌋₊ (e N) := by
  choose F hf using fun j => weak_flags h (R.other j)
  obtain ⟨V,hV⟩ := list_moment (fun _ : Unit => F)
  obtain ⟨e,he,hs⟩ := step_guarantee r V hy hm
  let j₀ : Fin r := ⟨0,hr⟩
  have hu : g*log 2 ≤ log 2 := by
    exact (hg _ (R.other j₀)).trans
      ((sub_le_self _ (entropy_range (weak_valid h) (mem_univ _)).1).trans
        (entropy_range h.ha (mem_univ _)).2)
  refine ⟨e,he,fun N hN => ?_⟩
  let G := fun j (_ : Fin N) => F j
  let h' : ∀ t, WeakMove i (copies N a t) (copies N c t) := fun _ => h
  let hf' : ∀ j t, MatchesMove i (R.sites j) (copies N a t) (copies N c t) (G j t) :=
    fun j _ => hf j
  let I := wInput R h' G hf'
  refine execute_code R h' G hf' (hs N hN I (fun j => ∑ t, chiNat (G j t)) ?_ ?_ ?_ ?_)
  · simp only [Fintype.card_fun,Fintype.card_fin,Bit]
    exact le_self_pow₀ (by norm_num) hN.ne'
  · simp only [Fintype.card_fun,Fintype.card_fin,Bit,Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)
  · intro j
    simp only [G,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,(hf j).credit,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg _ (R.other j)) (Nat.cast_nonneg N)
  intro j
  rw [tensor_moment]
  simp only [G,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hV () j) (Nat.cast_nonneg N)

end
end S7
