module

public import S7.Residual
public import S7.Capacity

/-! Binary effects, normalized GHZ targets and physical output amplitudes
for Proposition 10. A functional may describe a subnormalized event. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace
noncomputable section

abbrev QState (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := (H →L[ℂ] H) → ℝ

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Close (ρ σ : QState H) (ε : ℝ) : Prop :=
  ∀ M, 0 ≤ M → M ≤ 1 → |ρ M - σ M| ≤ ε

theorem close_add {ρ σ τ : QState H} {ε δ : ℝ} (h : Close ρ σ ε) (g : Close σ τ δ) :
    Close ρ τ (ε+δ) :=
  fun M hp hu => (abs_sub_le _ (σ M) _).trans (add_le_add (h _ hp hu) (g _ hp hu))

theorem overlap_effect (v x : H) :
    vectorState x (rankOne ℂ v v) = ‖⟪v,x⟫_ℂ‖^2 := by
  change (⟪rankOne ℂ v v x,x⟫_ℂ).re = _
  rw [rankOne_apply,inner_smul_left,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem close_target [CompleteSpace H] {ρ : QState H} {x : H} (hx : ‖x‖ = 1)
    {ε : ℝ} (h : Close ρ (vectorState x) ε) :
    1-ε ≤ ρ (rankOne ℂ x x) := by
  have he := isStarProjection_rankOne_self (𝕜:=ℂ) hx
  have hu := h _ he.nonneg he.le_one
  rw [overlap_effect,inner_self_eq_norm_sq_to_K,hx] at hu
  simp at hu
  linarith [(abs_le.mp hu).1]

abbrev OutSpace (ι : Type) (d : ℕ) := EuclideanSpace ℂ (ι → Fin d)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ}

def target (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : OutSpace ι d :=
  (↑(√(d:ℝ)) : ℂ)⁻¹ • ∑ k : Fin d, EuclideanSpace.single (fun _ => k) 1

def resultKet (A : Rows ι n d) : OutSpace ι d := WithLp.toLp 2 (output A)

theorem target_inner (x : OutSpace ι d) :
    ⟪target ι d,x⟫_ℂ = (↑(√(d:ℝ)) : ℂ)⁻¹ * ∑ k : Fin d, x (fun _ => k) := by
  simp [target,inner_smul_left,sum_inner,EuclideanSpace.inner_single_left]

theorem target_unit [Nonempty ι] (hd : 0 < d) : ‖target ι d‖ = 1 := by
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have hs (k : Fin d) :
      (∑ l : Fin d, EuclideanSpace.single (fun _ : ι => l) (1:ℂ)) (fun _ => k) = 1 := by
    have eq (l : Fin d) : (fun _ : ι => k) = (fun _ => l) ↔ k = l :=
      ⟨fun h => congrFun h i,fun h => by rw [h]⟩
    simp [Pi.single_apply,eq]
  have he : ⟪target ι d,target ι d⟫_ℂ = 1 := by
    rw [target_inner]
    have hx (k : Fin d) : target ι d (fun _ => k) = (↑(√(d:ℝ)) : ℂ)⁻¹ := by
      rw [target,PiLp.smul_apply,hs,smul_eq_mul,mul_one]
    simp_rw [hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hq : (↑(√(d:ℝ)) : ℂ)^2 = d := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]; simp
    have hp : (↑(√(d:ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr
      (show 0 < (d:ℝ) by positivity)).ne'
    field_simp
    exact hq.symm
  have h : ‖target ι d‖^2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜:=ℂ),he,RCLike.one_re]
  nlinarith [norm_nonneg (target ι d)]

theorem output_trace (A : Rows ι n d) :
    vectorState (resultKet A) 1 = success A := by
  rw [vector_one,EuclideanSpace.norm_sq_eq]; rfl

theorem output_overlap (A : Rows ι n d) :
    vectorState (resultKet A) (rankOne ℂ (target ι d) (target ι d)) = ghzMass A := by
  rw [overlap_effect,target_inner,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt (by positivity),← div_eq_inv_mul]
  rfl

end
end S7
