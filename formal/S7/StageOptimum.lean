module

public import S7.PureRecursion

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section SalekWinterOptimum

def swRates {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) : Set ℝ :=
  {g | ∃ R : ι → ℝ, SWFeasible S R ∧ g = shannon S.P - ∑ i, R i}

def swOpt {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) : ℝ :=
  sSup (swRates S)

def swOptBits {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) : ℝ :=
  swOpt S / log 2

def swMinSum {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) : ℝ :=
  sInf ((fun R : ι → ℝ => ∑ i, R i) '' {R | SWFeasible S R})

theorem swRates_nonempty {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) : (swRates S).Nonempty := by
  let B : ℝ := ∑ j : ι, ∑ L ∈ (univ.erase j).powerset, condSW S j L
  have hB_nn : 0 ≤ B :=
    sum_nonneg fun j _ => sum_nonneg fun L _ => condSW_nonneg S j L
  let R : ι → ℝ := fun _ => B
  have hR : SWFeasible S R := by
    intro j L hL
    by_cases hne : L.Nonempty
    · have h1 : (1 : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hsum : (∑ _i ∈ L, R _i) = (L.card : ℝ) * B := by
        simp [R]
      rw [hsum]
      have hterm1 : condSW S j L ≤ ∑ L' ∈ (univ.erase j).powerset, condSW S j L' :=
        single_le_sum (fun L' _ => condSW_nonneg S j L') (mem_powerset.mpr hL)
      have hterm2 : (∑ L' ∈ (univ.erase j).powerset, condSW S j L') ≤ B := by
        dsimp only [B]
        exact single_le_sum (f := fun j' => ∑ L' ∈ (univ.erase j').powerset, condSW S j' L')
          (fun j' _ => sum_nonneg fun L' _ => condSW_nonneg S j' L') (mem_univ j)
      exact (hterm1.trans hterm2).trans (le_mul_of_one_le_left hB_nn h1)
    · rw [not_nonempty_iff_eq_empty.mp hne, condSW_empty, sum_empty]
  exact ⟨shannon S.P - ∑ i, R i, R, hR, rfl⟩

theorem swRates_bddAbove {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) (hr : 2 ≤ Fintype.card ι) : BddAbove (swRates S) := by
  refine ⟨shannon S.P, ?_⟩
  rintro g ⟨R, hR, rfl⟩
  have hsum : 0 ≤ ∑ i, R i := sum_nonneg fun i _ => sw_rate_nonneg S hr hR i
  linarith

theorem swOpt_le_of_forall {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) {U : ℝ}
    (h : ∀ R : ι → ℝ, SWFeasible S R → shannon S.P - ∑ i, R i ≤ U) :
    swOpt S ≤ U :=
  csSup_le (swRates_nonempty S) (by rintro g ⟨R, hR, rfl⟩; exact h R hR)

theorem le_swOpt_of_feasible {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) (hr : 2 ≤ Fintype.card ι)
    {R : ι → ℝ} (hR : SWFeasible S R) :
    shannon S.P - ∑ i, R i ≤ swOpt S :=
  le_csSup (swRates_bddAbove S hr) ⟨R, hR, rfl⟩

theorem swOpt_eq_shannon_sub_sInf {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) (hr : 2 ≤ Fintype.card ι) :
    swOpt S = shannon S.P - swMinSum S := by
  let A : Set ℝ := (fun R : ι → ℝ => ∑ i, R i) '' {R | SWFeasible S R}
  obtain ⟨g₀, R₀, hR₀, _⟩ := swRates_nonempty S
  have hA_ne : A.Nonempty := ⟨∑ i, R₀ i, R₀, hR₀, rfl⟩
  have hA_bdd : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro s ⟨R, hR, rfl⟩
    exact sum_nonneg fun i _ => sw_rate_nonneg S hr hR i
  apply le_antisymm
  · apply swOpt_le_of_forall
    intro R hR
    have hs : sInf A ≤ ∑ i, R i := csInf_le hA_bdd ⟨R, hR, rfl⟩
    change shannon S.P - ∑ i, R i ≤ shannon S.P - sInf A
    linarith
  · have hinf : swOpt S ≥ shannon S.P - sInf A := by
      have hle : shannon S.P - swOpt S ≤ sInf A := by
        apply le_csInf hA_ne
        rintro s ⟨R, hR, rfl⟩
        have hg := le_swOpt_of_feasible S hr hR
        linarith
      linarith
    exact hinf

theorem one_sender_swOpt_eq {ι : Type} {X H : ι → Type}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (S : StageOut ι X H) {i : ι} (hr : 2 ≤ Fintype.card ι)
    (hsub : ∀ k, k ≠ i → Subsingleton (X k)) :
    have hne : (univ.erase i).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
    swOpt S = (univ.erase i).inf' hne (senderInfo S) := by
  intro hne
  exact (one_sender_sw S hr hsub).csSup_eq

end SalekWinterOptimum

end
end S7
