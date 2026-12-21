module

public import S7.GramLaw

/-! Sorting a word's spectrum, including arbitrary repetitions and zeros,
does not change the state. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {I J H W : Type} [Fintype I] [Fintype J] [Fintype W] [Nonempty W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def sortAt (p : I → ℝ) : Fin (Fintype.card I) ≃ I :=
  let a := (Fintype.equivFin I).symm
  (Tuple.sort (p ∘ a)).trans a

def ordered (p : W → I → ℝ) (u : W → I → H) (q : J → ℝ) (v : OrthonormalBasis J ℂ H)
    (hp : ∀ w i, 0 ≤ p w i) (hn : ∀ w, ∑ i, p w i = 1) (hu : ∀ w i, ‖u w i‖ = 1)
    (hm : ∀ x, avg (fun w => ∑ i, p w i*‖⟪u w i,x⟫_ℂ‖^2) = ∑ k, q k*‖⟪v k,x⟫_ℂ‖^2) :
    Flags W H (Fintype.card I) (Fintype.card J) where
  p w i := p w (sortAt (p w) i)
  u w i := u w (sortAt (p w) i)
  nn w _ := hp w _
  norm w := ((sortAt (p w)).sum_comp (p w)).trans (hn w)
  sorted w := Tuple.monotone_sort (p w ∘ (Fintype.equivFin I).symm)
  unit w _ := hu w _
  q k := q ((Fintype.equivFin J).symm k)
  v := v.reindex (Fintype.equivFin J)
  expansion x := by
    rw [OrthonormalBasis.coe_reindex]
    change avg (fun w => ∑ i, p w (sortAt (p w) i)*
      vectorState (u w (sortAt (p w) i)) (rankOne ℂ x x)) = _
    simp only [overlap_effect,norm_inner_symm x,Function.comp_apply]
    rw [(Fintype.equivFin J).symm.sum_comp (fun k => q k*‖⟪v k,x⟫_ℂ‖^2),← hm]
    exact congrArg avg (funext fun w =>
      (sortAt (p w)).sum_comp (fun i => p w i*‖⟪u w i,x⟫_ℂ‖^2))

omit [Nonempty W] in
theorem ordered_state (p : W → I → ℝ) (u : W → I → H) (q : J → ℝ)
    (v : OrthonormalBasis J ℂ H) hp hn hu hm (w : W) (T : H →L[ℂ] H) :
    wordState (ordered p u q v hp hn hu hm) w T = ∑ i, p w i*vectorState (u w i) T :=
  (sortAt (p w)).sum_comp (fun i => p w i*vectorState (u w i) T)

variable [CompleteSpace H] [FiniteDimensional ℂ H]

omit [Nonempty W] in
theorem density_flags (A : W → H →L[ℂ] H) (B : H →L[ℂ] H)
    (ha : ∀ w, 0 ≤ A w) (hb : 0 ≤ B) (hn : ∀ w, trState (A w) 1 = 1)
    (hm : ∀ T, avg (fun w => trState (A w) T) = trState B T) :
    ∃ (n m : ℕ) (F : Flags W H n m), (∀ w T, wordState F w T = trState (A w) T) ∧
      (∀ w, shannon (F.p w) = vonNeumann (A w) (ha w)) ∧ shannon F.q = vonNeumann B hb := by
  let P := fun w => spectralData (A w) (ha w)
  let Q := spectralData B hb
  have ht (w) : ∑ i, (P w).p i = 1 := by
    rw [← obs_one]
    exact (congrFun (spectral_obs (A w) (ha w)) 1).trans (hn w)
  have he (x : H) : avg (fun w => ∑ i, (P w).p i*‖⟪(P w).e i,x⟫_ℂ‖^2) =
      ∑ k, Q.p k*‖⟪Q.e k,x⟫_ℂ‖^2 := by
    have h := hm (rankOne ℂ x x)
    simp only [← spectral_obs B hb,fun w => (spectral_obs (A w) (ha w)).symm,
      obs,overlap_effect,norm_inner_symm x] at h
    exact h
  let F := ordered (fun w => (P w).p) (fun w i => (P w).e i) Q.p Q.e
    (fun w => (P w).nn) ht (fun w => (P w).e.orthonormal.norm_eq_one) he
  refine ⟨_,_,F,?_,?_,?_⟩
  · intro w T
    unfold F
    rw [ordered_state,← spectral_obs (A w) (ha w)]
    rfl
  · exact fun w => (sortAt (P w).p).sum_comp (fun i => Real.negMulLog ((P w).p i))
  exact (Fintype.equivFin _).symm.sum_comp (fun i => Real.negMulLog (Q.p i))

end
end S7
