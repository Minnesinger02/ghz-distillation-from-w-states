module

public import S7.Recovery

/-! Corrected pure vectors. Write the output in its orthogonal label
blocks, retaining both the sender index and every receiver index.
Only the all-correct blocks have a component in the target vector. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem vector_one (x : H) : vectorState x 1 = ‖x‖^2 := by
  change (⟪x,x⟫_ℂ).re = _
  rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

theorem vector_norm (x : H) (T : H →L[ℂ] H) :
    vectorState x (star T*T) = ‖T x‖^2 := by
  change (⟪(star T) (T x),x⟫_ℂ).re = _
  rw [star_eq_adjoint,adjoint_inner_left,inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

theorem test_contraction (M : H →L[ℂ] H) (h0 : 0 ≤ M) (h1 : M ≤ 1) (x : H) :
    ‖(M+M-1) x‖ ≤ ‖x‖ := by
  let T := M+M-1
  have ht : IsSelfAdjoint T :=
    ((IsSelfAdjoint.of_nonneg h0).add (.of_nonneg h0)).sub (IsSelfAdjoint.one _)
  have ha : 0 ≤ M-M*M := by
    have hh := Commute.mul_nonneg h0 (sub_nonneg.mpr h1)
      ((Commute.one_right M).sub_right (Commute.refl _))
    rwa [mul_sub,mul_one] at hh
  have hb : star T*T ≤ 1 := by
    rw [ht.star_eq,← sub_nonneg,show 1-T*T = (M-M*M)+(M-M*M)+(M-M*M)+(M-M*M) by
      unfold T; noncomm_ring]
    exact add_nonneg (add_nonneg (add_nonneg ha ha) ha) ha
  have h := vector_mono x hb
  rw [vector_norm,vector_one] at h
  exact le_of_sq_le_sq h (norm_nonneg x)

theorem effect_gap (M : H →L[ℂ] H) (h0 : 0 ≤ M) (h1 : M ≤ 1)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |vectorState x M-vectorState y M| ≤ ‖x-y‖ := by
  let T := M+M-1
  have h : vectorState x T - vectorState y T =
      (⟪T x,x-y⟫_ℂ + ⟪T (x-y),y⟫_ℂ).re := by
    rw [inner_sub_right,map_sub T,inner_sub_left,sub_add_sub_cancel]
    exact (Complex.sub_re _ _).symm
  have he : |vectorState x T - vectorState y T| ≤ ‖x-y‖+‖x-y‖ := by
    rw [h]
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
      (add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_)))
    · exact (mul_le_mul_of_nonneg_right ((test_contraction M h0 h1 x).trans_eq hx)
        (norm_nonneg _)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_right (test_contraction M h0 h1 _) (norm_nonneg _)).trans_eq
      (by rw [hy,mul_one])
  simp only [T,map_sub,map_add,vector_one,hx,hy] at he
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem corrected_label {I : Type} [Fintype I] [DecidableEq I] (k : I)
    (T : I → H →L[ℂ] H) (U : I → H ≃ₗᵢ[ℂ] H) (x φ : H)
    (hc : U k x = φ) (hx : ‖x‖ = 1) (hn : ∑ i, star (T i) * T i = 1) :
    ∑ i, ‖U i (T i x) - (if i = k then φ else 0)‖^2 =
      2*(1-vectorState x (T k)) := by
  have hi := congrArg (vectorState x) hn
  simp only [map_sum,vector_norm,vector_one,hx,one_pow] at hi
  have he (i) : ‖U i (T i x) - (if i = k then φ else 0)‖^2 =
      ‖T i x‖^2 + (if i = k then (1-2*vectorState x (T k)) else 0) := by
    by_cases h : i = k
    · subst i
      rw [ite_eq_left rfl,ite_eq_left rfl,← hc,← map_sub,LinearIsometryEquiv.norm_map,
        norm_sub_sq (𝕜:=ℂ),hx,one_pow]
      change _ - 2*(⟪T k x,x⟫_ℂ).re + 1 = _ + (1-2*(⟪T k x,x⟫_ℂ).re)
      ring
    simp [h]
  simp_rw [he]
  rw [sum_add_distrib,hi,sum_ite_eq',ite_eq_left (mem_univ k)]
  ring

variable {E W K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype W] [Fintype K] [DecidableEq K] [Nonempty K] {n m r : ℕ}
    {F : Fin r → Flags W E n m}

theorem residual_distance (I : JointInput F (H →L[ℂ] H)) (u : K → W)
    (L : Fin r → K → (E →L[ℂ] E))
    (x : K → H) (φ : H) (U : K → (Fin r → K) → H ≃ₗᵢ[ℂ] H)
    (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1)
    (hv : ∀ k, I.ρ (u k) = vectorState (x k)) (hc : ∀ k, U k (fun _ => k) (x k) = φ) :
    √(avg fun k => ∑ out, ‖U k out (branchOp I L out (x k)) -
      (if out = (fun _ => k) then φ else 0)‖^2) = coherentError I L u := by
  have hx (k) : ‖x k‖ = 1 := by
    have h := I.norm (u k)
    rw [hv,vector_one] at h
    nlinarith [norm_nonneg (x k)]
  simp_rw [corrected_label _ _ _ _ _ (hc _) (hx _) (branch_complete I L hp hn)]
  have hk : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold coherentError realOverlap avg
  simp_rw [hv,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [mul_div_assoc,sub_div,div_self hk.ne']

end
end S7
