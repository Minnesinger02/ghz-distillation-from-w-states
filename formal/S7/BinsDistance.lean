module

public import S7.Binning
public import S7.OperatorEntropy

/-! The corrected channel on the whole superposition, with every
broadcast outcome included, satisfies the trace distance estimate. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
noncomputable section

variable {B K T W H G : Type} [Fintype B] [Fintype K] [Fintype T] [Fintype W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace H] in
theorem arbitrary_gap (M : H →L[ℂ] H) (hm : 0 ≤ M) (hu : M ≤ 1)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |vectorState x M - vectorState y M| ≤ 1 := by
  have hb (v : H) (h : ‖v‖ = 1) : 0 ≤ vectorState v M ∧ vectorState v M ≤ 1 := by
    have h1 := vector_mono v hm
    have h2 := vector_mono v hu
    rw [map_zero] at h1
    rw [vector_one,h,one_pow] at h2
    exact ⟨h1,h2⟩
  rw [abs_le]
  constructor <;> linarith [hb x hx,hb y hy]

theorem mix_distance (A : Channel T H G) {x : H} {y : G} (hx : ‖x‖ = 1)
    (p δ : T → ℝ) (v : T → G) (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, ‖v i‖ = 1)
    (ha : ∀ i M, vectorState (A.K i x) M = p i * vectorState (v i) M)
    (hd : ∀ i, Close (vectorState (v i)) (vectorState y) (δ i)) :
    Close (vectorState x ∘ pull A) (vectorState y) (∑ i, p i*δ i) := by
  have he := pull_vector A 1 x
  simp only [ha,pull_one,vector_one,hx,hv,one_pow,mul_one] at he
  intro M hm hu
  rw [Function.comp_apply,pull_vector]
  conv_lhs =>
    arg 1
    rhs
    rw [← one_mul (vectorState y M),he,sum_mul]
  simp only [ha,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hd i _ hm hu) (hp i)

variable [FiniteDimensional ℂ H] [Nonempty K] [Nonempty W]
    (e : ((B × K) ⊕ T) ≃ W) (D : B → K → H →ₗᵢ[ℂ] G)
    (R : H →ₗᵢ[ℂ] BlocksOf K G) (x : W → H)

def fullVector (b : B) := flagged (fun k => D b k (x (e (.inl (b,k)))))

omit [Fintype B] [Fintype T] [CompleteSpace H] [CompleteSpace G] in
theorem full_weight (b : B) (M : BlocksOf K G →L[ℂ] BlocksOf K G) :
    vectorState (binMap e D b (flagged x)) M =
      ((Fintype.card K:ℝ)/Fintype.card W)*vectorState (fullVector e D x b) M := by
  let a := (↑(√(Fintype.card W:ℝ)) : ℂ)⁻¹
  let c := (↑(√(Fintype.card K:ℝ)) : ℂ)
  have hc : c ≠ 0 := by
    have hp : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
    exact Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr hp).ne'
  have he : binMap e D b (flagged x) = (a*c) • fullVector e D x b := by
    ext k
    change D b k (a • x _) = (a*c) • (c⁻¹ • D b k (x _))
    rw [map_smul,← mul_smul,mul_assoc,mul_inv_cancel₀ hc,mul_one]
  rw [he,vector_rescale,norm_mul,mul_pow]
  simp only [a,c,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    inv_pow,sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card K),
    sq_sqrt (by positivity : (0:ℝ) ≤ Fintype.card W),div_eq_inv_mul]

theorem bins_close (y : BlocksOf K G) (hx : ∀ w, ‖x w‖ = 1) (hy : ‖y‖ = 1) :
    Close (vectorState (flagged x) ∘ pull (binChannel e D R)) (vectorState y)
      ((Fintype.card T : ℝ)/Fintype.card W + ∑ b, ((Fintype.card K : ℝ)/Fintype.card W)*
        ‖fullVector e D x b - y‖) := by
  let p := Sum.elim (fun _ : B => ((Fintype.card K:ℝ)/Fintype.card W))
      (fun _ : T => (Fintype.card W : ℝ)⁻¹)
  let v := Sum.elim (fullVector e D x) (fun t => R (x (e (.inr t))))
  let δ := Sum.elim (fun b => ‖fullVector e D x b-y‖) (fun _ : T => (1:ℝ))
  have hv (i) : ‖v i‖ = 1 := by
    cases i with
    | inl b => exact flagged_unit _ fun k => by simp [hx]
    | inr t => simp [v,hx]
  have hs : ∑ i, p i*δ i = (Fintype.card T : ℝ)/Fintype.card W +
      ∑ b, ((Fintype.card K : ℝ)/Fintype.card W)*‖fullVector e D x b - y‖ := by
    rw [Fintype.sum_sum_type,add_comm]
    simp [p,δ,div_eq_mul_inv]
  rw [← hs]
  refine mix_distance _ (flagged_unit x hx) p δ v ?_ hv ?_ ?_
  · rintro (b|t) <;> simp only [p,Sum.elim_inl,Sum.elim_inr] <;> positivity
  · rintro (b|t) M
    · exact full_weight e D x b M
    change vectorState (R ((↑(√(Fintype.card W:ℝ)) : ℂ)⁻¹ • x (e (.inr t)))) M =
      (Fintype.card W:ℝ)⁻¹ * vectorState (R (x (e (.inr t)))) M
    rw [map_smul,vector_rescale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      inv_pow,sq_sqrt (by positivity)]
  rintro (b|t) M hm hu
  · exact effect_gap M hm hu (hv (.inl b)) hy
  exact arbitrary_gap M hm hu (hv (.inr t)) hy

end
end S7
