module

public import S7.Arrays

/-! Construct the JointInput from the single-position marginals.
The flag ensemble comes from actual density operators. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {D W ι ν : Type} [Fintype D] [DecidableEq D] [Fintype W] [Nonempty W]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {r n m : ℕ}

omit [DecidableEq D] in
theorem spectral_resolution (A : Register D →L[ℂ] Register D) (ha : 0 ≤ A) :
    A = spectralSum (spectralData A ha).p (spectralData A ha).e := by
  let P := spectralData A ha
  have he (j) : A (P.e j) = (P.p j:ℂ) • P.e j :=
    (IsSelfAdjoint.of_nonneg ha).isSymmetric.apply_eigenvectorBasis rfl j
  apply ContinuousLinearMap.coe_injective
  refine P.e.toBasis.ext fun j => ?_
  change A (P.e j) = spectralSum P.p P.e (P.e j)
  rw [he,spectralSum,sum_apply,sum_eq_single j]
  · simp [rankOne_apply,inner_self_eq_norm_sq_to_K,P.e.orthonormal.norm_eq_one]
  · intro k _ h
    simp [rankOne_apply,P.e.orthonormal.inner_eq_zero h]
  simp

omit [DecidableEq D] [Nonempty W] in
theorem local_flags (i : ι) (x : W → Register (ι → D)) (ψ : Register (ι → D))
    (hx : ∀ w, ‖x w‖ = 1)
    (hm : ∀ T, avg (fun w => trState (reduceTo i (x w)) T) = trState (reduceTo i ψ) T) :
    ∃ F : Flags W (Register D) (Fintype.card D) (Fintype.card D),
      (∀ w, reduceTo i (x w) = spectralSum (F.p w) (F.u w)) ∧
      chiNat F = vonNeumann (reduceTo i ψ) (reduce_pos _ _) -
        avg (fun w => vonNeumann (reduceTo i (x w)) (reduce_pos _ _)) ∧
      (∀ w, Orthonormal ℂ (F.u w)) ∧
      (∀ w, ∃ e : Fin (Fintype.card D) ≃ Fin (Module.finrank ℂ (Register D)),
        ∀ j, F.p w j = (spectralData (reduceTo i (x w)) (reduce_pos _ _)).p (e j)) ∧
      ∃ e : Fin (Fintype.card D) ≃ Fin (Module.finrank ℂ (Register D)),
        ∀ j, F.q j = (spectralData (reduceTo i ψ) (reduce_pos _ _)).p (e j) := by
  let P := fun w => spectralData (reduceTo i (x w)) (reduce_pos _ _)
  let Q := spectralData (reduceTo i ψ) (reduce_pos _ _)
  have hn w : ∑ j, (P w).p j = 1 := by
    rw [← obs_one]
    unfold P
    rw [spectral_obs,reduce_trace]
    change vectorState (x w) (siteHom i 1) = _
    rw [map_one,vector_one,hx,one_pow]
  have he (y : Register D) : avg (fun w => ∑ j, (P w).p j*‖⟪(P w).e j,y⟫_ℂ‖^2) =
      ∑ k, Q.p k*‖⟪Q.e k,y⟫_ℂ‖^2 := by
    have h := hm (rankOne ℂ y y)
    simp only [← spectral_obs (reduceTo i ψ) (reduce_pos _ _),
      fun w => (spectral_obs (reduceTo i (x w)) (reduce_pos _ _)).symm,
      obs,overlap_effect,norm_inner_symm y] at h
    exact h
  generalize hd : Fintype.card D = d
  have hd' : Fintype.card (Fin (Module.finrank ℂ (Register D))) = d := by
    rw [Fintype.card_fin,finrank_euclideanSpace,hd]
  subst d
  rw [← hd']
  let F := ordered (fun w => (P w).p) (fun w j => (P w).e j) Q.p Q.e
    (fun w => (P w).nn) hn (fun w => (P w).e.orthonormal.norm_eq_one) he
  refine ⟨F,?_,?_,fun w => (P w).e.orthonormal.comp (sortAt (P w).p) (sortAt (P w).p).injective,
    fun w => ⟨sortAt (P w).p,fun _ => rfl⟩,⟨(Fintype.equivFin _).symm,fun _ => rfl⟩⟩
  · intro w
    exact (spectral_resolution _ (reduce_pos i (x w))).trans
      ((sortAt (P w).p).sum_comp (fun j =>
        ((P w).p j:ℂ) • rankOne ℂ ((P w).e j) ((P w).e j))).symm
  refine congrArg₂ (· - ·) ?_ (congrArg avg (funext fun w => ?_))
  · exact (Fintype.equivFin _).symm.sum_comp (fun j => Real.negMulLog (Q.p j))
  exact (sortAt (P w).p).sum_comp (fun j => Real.negMulLog ((P w).p j))

def localInput (sites : Fin r ↪ ι) (x : ν → W → Register (ι → D))
    (F : Fin r → ν → Flags W (Register D) n m)
    (h : Fintype.card (Fin m) = Fintype.card D)
    (hx : ∀ t w, ‖x t w‖ = 1)
    (hm : ∀ j t w, reduceTo (sites j) (x t w) = spectralSum ((F j t).p w) ((F j t).u w)) :
    JointInput (fun j => tensorFlags (F j) h)
      (Register (ι → ν → D) →L[ℂ] Register (ι → ν → D)) where
  lift j := siteHom (sites j)
  pos j := site_mono (sites j)
  commute i j hij A B := site_commute (sites.injective.ne hij) A B
  ρ w := vectorState (collectKet fun t => x t (w t))
  mono _ := vector_mono _
  norm w := by rw [vector_one,collect_unit _ (fun t => hx t (w t)),one_pow]
  marginal w j A := by
    change vectorState _ (atSite (sites j) A) = _
    rw [← reduce_trace,collect_marginal (sites j) _ (F j) w h (fun t => hm j t (w t)),spectral_tr]
    rfl

end
end S7
