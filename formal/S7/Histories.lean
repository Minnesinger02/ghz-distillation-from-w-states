module

public import S7.PhysicalStep

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section HistoryTreeRecursion

/-- Explicit finite conditional history tree of Section 6.1 on finite pools of
true physical pure factors. Instruments in a stage are fixed independently on
each selected factor before outcomes of that stage are sampled; continuations
may depend arbitrarily on the stage outcomes, regroup survivors, apply free
local Hilbert-space linear isometries, discard factors, or time-share. Credits
are measured in bits (`swOptBits`). -/
inductive HistoryTree (r : ℕ) :
    ∀ {I : Type} [Fintype I] [DecidableEq I], (I → PhysFactor r) → ℝ → Prop where
  | terminate {I : Type} [Fintype I] [DecidableEq I] (φ : I → PhysFactor r) :
      HistoryTree r φ 0
  | discard {I : Type} [Fintype I] [DecidableEq I]
      (S : Finset I) (φ : I → PhysFactor r) {g : ℝ}
      (h : HistoryTree r (fun i : {i : I // i ∈ S} => φ i.1) g) :
      HistoryTree r φ g
  | relabel {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : J ≃ I) (φ : I → PhysFactor r) {g : ℝ}
      (h : HistoryTree r (fun j : J => φ (e j)) g) :
      HistoryTree r φ g
  | localIso {I : Type} [Fintype I] [DecidableEq I]
      (φ : I → PhysFactor r)
      {E : I → Fin r → Type}
      [∀ i q, NormedAddCommGroup (E i q)] [∀ i q, InnerProductSpace ℂ (E i q)]
      [∀ i q, CompleteSpace (E i q)] [∀ i q, FiniteDimensional ℂ (E i q)]
      (U : ∀ i : I, ∀ q : Fin r, Register ((φ i).D q) →ₗᵢ[ℂ] E i q) {g : ℝ}
      (h : HistoryTree r (fun i => isoPhysFactor (φ i) (U i)) g) :
      HistoryTree r φ g
  | timeShare {I : Type} [Fintype I] [DecidableEq I]
      {κ : Type} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
      (φ : I → PhysFactor r) (g : κ → ℝ)
      (h : ∀ k, HistoryTree r φ (g k)) :
      HistoryTree r φ (∑ k, w k * g k)
  | announceStage {I F U : Type}
      [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
      (e : (F ⊕ U) ≃ I) (φ : I → PhysFactor r)
      {X E : F → Fin r → Type}
      [∀ f q, Fintype (X f q)] [∀ f q, DecidableEq (X f q)]
      [∀ f q, NormedAddCommGroup (E f q)] [∀ f q, InnerProductSpace ℂ (E f q)]
      [∀ f q, CompleteSpace (E f q)] [∀ f q, FiniteDimensional ℂ (E f q)]
      (M : ∀ f : F, ∀ q : Fin r, Channel (X f q) (Register ((φ (e (.inl f))).D q)) (E f q))
      (g : (∀ q : Fin r, ∀ f : F, X f q) → ℝ)
      (h : ∀ x : (∀ q : Fin r, ∀ f : F, X f q),
        0 < (physStage (fun f => φ (e (.inl f))) M).P x →
          HistoryTree r
            (Sum.elim
              (fun f => physPost (φ (e (.inl f))) (M f) (fun q => x q f))
              (fun u => φ (e (.inr u))))
            (g x)) :
      HistoryTree r φ
        (∑ x, (physStage (fun f => φ (e (.inl f))) M).P x * g x)
  | codedStage {I F U : Type}
      [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
      (e : (F ⊕ U) ≃ I) (φ : I → PhysFactor r)
      {X E : F → Fin r → Type}
      [∀ f q, Fintype (X f q)] [∀ f q, DecidableEq (X f q)]
      [∀ f q, NormedAddCommGroup (E f q)] [∀ f q, InnerProductSpace ℂ (E f q)]
      [∀ f q, CompleteSpace (E f q)] [∀ f q, FiniteDimensional ℂ (E f q)]
      (M : ∀ f : F, ∀ q : Fin r, Channel (X f q) (Register ((φ (e (.inl f))).D q)) (E f q))
      (g : (∀ q : Fin r, ∀ f : F, X f q) → ℝ)
      (h : ∀ x : (∀ q : Fin r, ∀ f : F, X f q),
        0 < (physStage (fun f => φ (e (.inl f))) M).P x →
          HistoryTree r
            (Sum.elim
              (fun f => physPost (φ (e (.inl f))) (M f) (fun q => x q f))
              (fun u => φ (e (.inr u))))
            (g x)) :
      HistoryTree r φ
        (swOptBits (physStage (fun f => φ (e (.inl f))) M) +
          ∑ x, (physStage (fun f => φ (e (.inl f))) M).P x * g x)

theorem historyTree_potential_bound {r : ℕ} (hr : 2 ≤ r)
    {I : Type} [Fintype I] [DecidableEq I]
    {φ : I → PhysFactor r} {g : ℝ} (htree : HistoryTree r φ g) :
    ∀ (s : I → PhaseState (Fin r)),
      (∀ i : I, WRepresentable (φ i) (s i)) →
        g * log 2 ≤ ∑ i : I, potential univ (s i).a := by
  have hr_card : 2 ≤ (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin]; exact hr
  induction htree with
  | terminate φ =>
    intro s _
    rw [zero_mul]
    exact sum_nonneg fun i _ => potential_nonneg hr_card (s i).valid.nn (s i).valid.norm
  | @discard I _ _ S φ g _ ih =>
    intro s hrep
    refine (ih (fun i => s i.1) (fun i => hrep i.1)).trans ?_
    rw [sum_coe_sort S (fun i => potential univ (s i).a)]
    exact sum_le_univ_sum_of_nonneg fun i =>
      potential_nonneg hr_card (s i).valid.nn (s i).valid.norm
  | relabel e φ _ ih =>
    intro s hrep
    refine (ih (fun j => s (e j)) (fun j => hrep (e j))).trans_eq ?_
    exact e.sum_comp (fun i => potential univ (s i).a)
  | @localIso I _ _ φ E _ _ _ _ U g _ ih =>
    intro s hrep
    exact ih s (fun i => isoPhysFactor_representable (hrep i) (U i))
  | timeShare w hw hsum φ g _ ih =>
    intro s hrep
    rw [sum_mul]
    simp_rw [mul_assoc]
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k s hrep) (hw k)).trans_eq ?_
    rw [← sum_mul, hsum, one_mul]
  | @announceStage I F U _ _ _ _ _ _ e φ X E _ _ _ _ _ _ M g _ ih =>
    intro s hrep
    let φF : F → PhysFactor r := fun f => φ (e (.inl f))
    let sF : F → PhaseState (Fin r) := fun f => s (e (.inl f))
    let sU : U → PhaseState (Fin r) := fun u => s (e (.inr u))
    obtain ⟨sNext, hrepNext, hann_bd, _⟩ :=
      physStage_potential_step hr φF sF (fun f => hrep (e (.inl f))) M
    let S := physStage φF M
    rw [sum_mul]
    have hterm_le :
        (∑ x, S.P x * g x * log 2) ≤
          ∑ x, S.P x * ((∑ f : F, potential univ (sNext x f).a) +
            ∑ u : U, potential univ (sU u).a) := by
      refine sum_le_sum fun x _ => ?_
      rcases (S.nn x).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul, zero_mul]
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hih := ih x hpos (Sum.elim (sNext x) sU) (by
          rintro (f | u)
          · exact hrepNext x hpos f
          · exact hrep (e (.inr u)))
        simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hih
    have hsplit_sum :
        (∑ x, S.P x * ((∑ f : F, potential univ (sNext x f).a) +
          ∑ u : U, potential univ (sU u).a)) =
        (∑ x, S.P x * ∑ f : F, potential univ (sNext x f).a) +
          ∑ u : U, potential univ (sU u).a := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, S.total, one_mul]
    have htot_in :
        (∑ f : F, potential univ (sF f).a) + (∑ u : U, potential univ (sU u).a) =
          ∑ i : I, potential univ (s i).a := by
      rw [← Fintype.sum_sum_type (f := fun z : F ⊕ U => potential univ (s (e z)).a)]
      exact e.sum_comp (fun i => potential univ (s i).a)
    linarith [hterm_le, hsplit_sum, hann_bd, htot_in]
  | @codedStage I F U _ _ _ _ _ _ e φ X E _ _ _ _ _ _ M g _ ih =>
    intro s hrep
    let φF : F → PhysFactor r := fun f => φ (e (.inl f))
    let sF : F → PhaseState (Fin r) := fun f => s (e (.inl f))
    let sU : U → PhaseState (Fin r) := fun u => s (e (.inr u))
    obtain ⟨sNext, hrepNext, _, hcod_bd⟩ :=
      physStage_potential_step hr φF sF (fun f => hrep (e (.inl f))) M
    let S := physStage φF M
    rw [add_mul, swOptBits, div_mul_cancel₀ _ log_two_pos.ne', sum_mul]
    have hterm_le :
        (∑ x, S.P x * g x * log 2) ≤
          ∑ x, S.P x * ((∑ f : F, potential univ (sNext x f).a) +
            ∑ u : U, potential univ (sU u).a) := by
      refine sum_le_sum fun x _ => ?_
      rcases (S.nn x).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, zero_mul, zero_mul]
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hih := ih x hpos (Sum.elim (sNext x) sU) (by
          rintro (f | u)
          · exact hrepNext x hpos f
          · exact hrep (e (.inr u)))
        simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hih
    have hsplit_sum :
        (∑ x, S.P x * ((∑ f : F, potential univ (sNext x f).a) +
          ∑ u : U, potential univ (sU u).a)) =
        (∑ x, S.P x * ∑ f : F, potential univ (sNext x f).a) +
          ∑ u : U, potential univ (sU u).a := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, S.total, one_mul]
    have htot_in :
        (∑ f : F, potential univ (sF f).a) + (∑ u : U, potential univ (sU u).a) =
          ∑ i : I, potential univ (s i).a := by
      rw [← Fintype.sum_sum_type (f := fun z : F ⊕ U => potential univ (s (e z)).a)]
      exact e.sum_comp (fun i => potential univ (s i).a)
    linarith [hterm_le, hsplit_sum, hcod_bd, htot_in]

end HistoryTreeRecursion

end
end S7
