module

public import S7.LocalData
public import S7.SalekWinter

/-! A uniform word letter supplies its own average density. The spectra
and entropy bound are consequences of the given branch vectors. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {D W ι : Type} [Fintype D] [Fintype W] [Nonempty W] [Fintype ι] [DecidableEq ι]

def uniformDensity (i : ι) (x : W → Register (ι → D)) :=
  (↑((Fintype.card W:ℝ)⁻¹) : ℂ) • ∑ w, reduceTo i (x w)

omit [Nonempty W] in
theorem uniformDensity_nonneg (i : ι) (x : W → Register (ι → D)) :
    0 ≤ uniformDensity i x :=
  smul_op_nonneg (by positivity) (sum_nonneg fun _ _ => reduce_pos _ _)

omit [Nonempty W] in
theorem uniformDensity_obs (i : ι) (x : W → Register (ι → D))
    (T : Register D →L[ℂ] Register D) :
    avg (fun w => trState (reduceTo i (x w)) T) = trState (uniformDensity i x) T := by
  rw [avg,div_eq_inv_mul,uniformDensity,trState_smul_real,trState_finset_sum]

def letterInfo (i : ι) (x : W → Register (ι → D)) :=
  vonNeumann (uniformDensity i x) (uniformDensity_nonneg i x) -
    avg (fun w => vonNeumann (reduceTo i (x w)) (reduce_pos _ _))

theorem letter_cap [DecidableEq W] (i : ι) (x : W → Register (ι → D))
    (hx : ∀ w, ‖x w‖ = 1) : letterInfo i x ≤ log (Fintype.card W) := by
  let p := fun _ : W => (Fintype.card W:ℝ)⁻¹
  have hp : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hu : shannon p = log (Fintype.card W) := by
    simp only [shannon,p,negMulLog_def,log_inv,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have ht (w : W) : trState (reduceTo i (x w)) 1 = 1 := by
    rw [reduce_trace]
    change vectorState (x w) (siteHom i 1) = _
    rw [map_one,vector_one,hx,one_pow]
  rw [← hu,letterInfo,avg,div_eq_inv_mul,mul_sum]
  refine holevo_shannon p (fun _ => by unfold p; positivity) _ _ (fun _ => reduce_pos _ _) ht
    (uniformDensity_nonneg i x) ?_
  intro T
  rw [← uniformDensity_obs,avg,div_eq_inv_mul,mul_sum]

omit [Nonempty W] in
theorem letter_flags (i : ι) (x : W → Register (ι → D))
    (hx : ∀ w, ‖x w‖ = 1) :
    ∃ F : Flags W (Register D) (Fintype.card D) (Fintype.card D),
      (∀ w, reduceTo i (x w) = spectralSum (F.p w) (F.u w)) ∧
      chiNat F = letterInfo i x ∧
      (∀ w, Orthonormal ℂ (F.u w)) ∧
      (∀ w, ∃ e : Fin (Fintype.card D) ≃ Fin (Module.finrank ℂ (Register D)),
        ∀ j, F.p w j = (spectralData (reduceTo i (x w)) (reduce_pos _ _)).p (e j)) ∧
      ∃ e : Fin (Fintype.card D) ≃ Fin (Module.finrank ℂ (Register D)),
        ∀ j, F.q j = (spectralData (uniformDensity i x) (uniformDensity_nonneg i x)).p (e j) := by
  let P := fun w => spectralData (reduceTo i (x w)) (reduce_pos _ _)
  let Q := spectralData (uniformDensity i x) (uniformDensity_nonneg i x)
  have hn w : ∑ j, (P w).p j = 1 := by
    rw [← obs_one]
    unfold P
    rw [spectral_obs,reduce_trace]
    change vectorState (x w) (siteHom i 1) = _
    rw [map_one,vector_one,hx,one_pow]
  have he (y : Register D) : avg (fun w => ∑ j, (P w).p j*‖⟪(P w).e j,y⟫_ℂ‖^2) =
      ∑ k, Q.p k*‖⟪Q.e k,y⟫_ℂ‖^2 := by
    have h := uniformDensity_obs i x (rankOne ℂ y y)
    simp only [← spectral_obs (uniformDensity i x) (uniformDensity_nonneg i x),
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

end
end S7
