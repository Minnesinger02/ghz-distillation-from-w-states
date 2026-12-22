module

public import S7.JointStage

/-! Tensor products of per-party local registers with party-dependent
dimensions, partial traces along one party, and product channels across
all parties. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

abbrev PartySpace (ι : Type) (α : ι → Type) :=
  EuclideanSpace ℂ (∀ i : ι, α i)

section Slice
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Type} [∀ i, Fintype (α i)]

abbrev PiRest (α : ι → Type) (i : ι) := ∀ j : {j : ι // j ≠ i}, α j.1

def piSlice (i : ι) (x : PartySpace ι α) (z : PiRest α i) : Register (α i) :=
  WithLp.toLp 2 fun a => x (splitFactorEquiv α i (a, z))

theorem piSlice_inner (i : ι) (x y : PartySpace ι α) :
    ⟪x, y⟫_ℂ = ∑ z : PiRest α i, ⟪piSlice i x z, piSlice i y z⟫_ℂ := by
  rw [PiLp.inner_apply, ← (splitFactorEquiv α i).sum_comp (fun d => ⟪x d, y d⟫_ℂ),
    Fintype.sum_prod_type, sum_comm]
  rfl

theorem piSlice_norm_sq (i : ι) (x : PartySpace ι α) :
    ‖x‖ ^ 2 = ∑ z : PiRest α i, ‖piSlice i x z‖ ^ 2 := by
  have h := congrArg RCLike.re (piSlice_inner i x x)
  rw [map_sum, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  exact h.trans (sum_congr rfl fun z _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (piSlice i x z)).symm)

def piReduceTo (i : ι) (x : PartySpace ι α) :
    Register (α i) →L[ℂ] Register (α i) :=
  ∑ z : PiRest α i, rankOne ℂ (piSlice i x z) (piSlice i x z)

theorem piReduce_pos (i : ι) (x : PartySpace ι α) : 0 ≤ piReduceTo i x := by
  refine sum_nonneg fun z _ => ?_
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro y
  rw [rankOne_apply, inner_smul_left, Complex.conj_mul']
  simp [← Complex.ofReal_pow]

theorem piReduce_inner (i : ι) (x : PartySpace ι α) (u v : Register (α i)) :
    ⟪u, piReduceTo i x v⟫_ℂ =
      ∑ z : PiRest α i, ⟪piSlice i x z, v⟫_ℂ * ⟪u, piSlice i x z⟫_ℂ := by
  unfold piReduceTo
  rw [sum_apply, inner_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [rankOne_apply, inner_smul_right]

theorem piReduce_trace1 (i : ι) {x : PartySpace ι α} (hx : ‖x‖ = 1) :
    trState (piReduceTo i x) 1 = 1 := by
  unfold piReduceTo
  rw [trState_finset_sum]
  have hterm (z : PiRest α i) :
      trState (rankOne ℂ (piSlice i x z) (piSlice i x z)) 1 = ‖piSlice i x z‖ ^ 2 := by
    rw [trace_pure, vector_one]
  simp_rw [hterm]
  rw [← piSlice_norm_sq i x, hx, one_pow]

end Slice

section DependentTensor
variable {F : Type} [Fintype F] [DecidableEq F]
  {D : F → Type} [∀ f, Fintype (D f)]

def piTensorKet (v : ∀ f, Register (D f)) : PartySpace F D :=
  WithLp.toLp 2 fun d => ∏ f, v f (d f)

theorem piTensor_inner (u v : ∀ f, Register (D f)) :
    ⟪piTensorKet u, piTensorKet v⟫_ℂ = ∏ f, ⟪u f, v f⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hterm (d : ∀ f, D f) :
      ⟪(piTensorKet u) d, (piTensorKet v) d⟫_ℂ =
        ∏ f, ⟪u f (d f), v f (d f)⟫_ℂ := by
    simp only [RCLike.inner_apply, piTensorKet, map_prod, prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun f df => ⟪u f df, v f df⟫_ℂ)]
  refine prod_congr rfl fun f _ => ?_
  rw [PiLp.inner_apply]

theorem piTensor_unit (v : ∀ f, Register (D f)) (hv : ∀ f, ‖v f‖ = 1) :
    ‖piTensorKet v‖ = 1 := by
  have h : ⟪piTensorKet v, piTensorKet v⟫_ℂ = 1 := by
    rw [piTensor_inner]
    simp [inner_self_eq_norm_sq_to_K, hv]
  have ht := norm_sq_eq_re_inner (𝕜 := ℂ) (piTensorKet v)
  rw [h, RCLike.one_re] at ht
  nlinarith [norm_nonneg (piTensorKet v)]

theorem piTensor_orthonormal {J : F → Type} [∀ f, Fintype (J f)]
    (v : ∀ f, OrthonormalBasis (J f) ℂ (Register (D f))) :
    Orthonormal ℂ (fun z : ∀ f, J f => piTensorKet (fun f => v f (z f))) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [piTensor_inner]
  split
  · next h =>
    subst y
    exact prod_eq_one fun f _ => by
      rw [orthonormal_iff_ite.mp (v f).orthonormal, ite_eq_left rfl]
  · next h =>
    obtain ⟨f, hf⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ f) ((v f).orthonormal.inner_eq_zero hf)

def piTensorBasis {J : F → Type} [∀ f, Fintype (J f)]
    (v : ∀ f, OrthonormalBasis (J f) ℂ (Register (D f)))
    (hc : ∀ f, Fintype.card (J f) = Fintype.card (D f)) :
    OrthonormalBasis (∀ f, J f) ℂ (PartySpace F D) :=
  OrthonormalBasis.mk (piTensor_orthonormal v)
    ((piTensor_orthonormal v).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, Fintype.card_pi, Fintype.card_pi]
      exact prod_congr rfl fun f _ => hc f)).ge

theorem piTensorBasis_apply {J : F → Type} [∀ f, Fintype (J f)]
    (v : ∀ f, OrthonormalBasis (J f) ℂ (Register (D f)))
    (hc : ∀ f, Fintype.card (J f) = Fintype.card (D f)) (z : ∀ f, J f) :
    piTensorBasis v hc z = piTensorKet (fun f => v f (z f)) := by
  rw [piTensorBasis, OrthonormalBasis.coe_mk]

theorem reg_finrank_card (E : Type) [Fintype E] :
    Fintype.card (Fin (Module.finrank ℂ (Register E))) = Fintype.card E := by
  rw [Fintype.card_fin, finrank_euclideanSpace]

def piTensorEigen (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f) :
    EigenData (PartySpace F D) (∀ f, Fin (Module.finrank ℂ (Register (D f)))) where
  e := piTensorBasis (fun f => (spectralData (A f) (hA f)).e) (fun f => reg_finrank_card (D f))
  p z := ∏ f, (spectralData (A f) (hA f)).p (z f)
  nn z := prod_nonneg fun f _ => (spectralData (A f) (hA f)).nn (z f)

def piTensorDensity (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f) :
    PartySpace F D →L[ℂ] PartySpace F D :=
  spectralSum (piTensorEigen A hA).p (piTensorEigen A hA).e

theorem piDensity_pos (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f) :
    0 ≤ piTensorDensity A hA := by
  unfold piTensorDensity spectralSum
  refine sum_nonneg fun z _ => smul_op_nonneg ((piTensorEigen A hA).nn z) ?_
  exact (isStarProjection_rankOne_self (𝕜 := ℂ)
    ((piTensorEigen A hA).e.orthonormal.norm_eq_one z)).nonneg

theorem piDensity_obs (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f) :
    obs (spectralData (piTensorDensity A hA) (piDensity_pos A hA)) =
      obs (piTensorEigen A hA) := by
  rw [spectral_obs]
  funext T
  let E := piTensorEigen A hA
  have heig (z) : piTensorDensity A hA (E.e z) = (E.p z : ℂ) • E.e z := by
    unfold piTensorDensity spectralSum
    rw [sum_apply, sum_eq_single z]
    · simp [E, rankOne_apply, inner_self_eq_norm_sq_to_K, E.e.orthonormal.norm_eq_one]
    · intro w _ hw
      simp [E, rankOne_apply, E.e.orthonormal.inner_eq_zero hw]
    · simp
  exact trace_diagonal (piTensorDensity A hA) E.e E.p heig T

theorem piDensity_inner [∀ f, DecidableEq (D f)]
    (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f)
    (y z : ∀ f, Register (D f)) :
    ⟪piTensorKet y, piTensorDensity A hA (piTensorKet z)⟫_ℂ =
      ∏ f, ⟪y f, A f (z f)⟫_ℂ := by
  unfold piTensorDensity piTensorEigen
  have hbe : ⇑(piTensorBasis (fun f => (spectralData (A f) (hA f)).e)
      (fun f => reg_finrank_card (D f))) =
      fun w => piTensorKet (fun f => (spectralData (A f) (hA f)).e (w f)) :=
    funext (piTensorBasis_apply _ _)
  dsimp only
  rw [hbe, spectral_form]
  simp only [piTensor_inner, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun f k =>
    ((spectralData (A f) (hA f)).p k : ℂ) *
      (⟪y f, (spectralData (A f) (hA f)).e k⟫_ℂ *
        ⟪(spectralData (A f) (hA f)).e k, z f⟫_ℂ))]
  refine prod_congr rfl fun f _ => ?_
  rw [← spectral_form, ← spectral_resolution (A f) (hA f)]

theorem piDensity_trace1 (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f)
    (hn : ∀ f, trState (A f) 1 = 1) :
    trState (piTensorDensity A hA) 1 = 1 := by
  rw [← spectral_obs (piTensorDensity A hA) (piDensity_pos A hA),
    piDensity_obs, obs_one]
  unfold piTensorEigen
  dsimp only
  rw [← Fintype.prod_sum]
  refine prod_eq_one fun f _ => ?_
  rw [← obs_one, spectral_obs]
  exact hn f

theorem piDensity_vonNeumann (A : ∀ f, Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f, 0 ≤ A f)
    (hn : ∀ f, trState (A f) 1 = 1) :
    vonNeumann (piTensorDensity A hA) (piDensity_pos A hA) =
      ∑ f, vonNeumann (A f) (hA f) := by
  unfold vonNeumann
  rw [same_obs_entropy _ (piTensorEigen A hA) (piDensity_obs A hA)]
  change shannon (fun z : ∀ f, Fin (Module.finrank ℂ (Register (D f))) =>
    ∏ f, (spectralData (A f) (hA f)).p (z f)) =
    ∑ f, shannon (spectralData (A f) (hA f)).p
  refine shannon_prod _ fun f => ?_
  rw [← obs_one, spectral_obs]
  exact hn f

theorem piDensity_prod_sum [∀ f, DecidableEq (D f)]
    {Z : F → Type} [∀ f, Fintype (Z f)]
    (w : ∀ f : F, Z f → ℝ) (W : F → ℝ)
    (A : ∀ f : F, Z f → Register (D f) →L[ℂ] Register (D f)) (hA : ∀ f z, 0 ≤ A f z)
    (C : ∀ f : F, Register (D f) →L[ℂ] Register (D f)) (hC : ∀ f, 0 ≤ C f)
    (heq : ∀ f : F, (∑ z : Z f, (w f z : ℂ) • A f z) = (W f : ℂ) • C f) :
    (∑ z : ∀ f : F, Z f,
      (Complex.ofReal (∏ f : F, w f (z f))) •
        piTensorDensity (fun f => A f (z f)) (fun f => hA f (z f))) =
    (Complex.ofReal (∏ f : F, W f)) • piTensorDensity C hC := by
  let V := piTensorBasis (fun f => stdOrthonormalBasis ℂ (Register (D f)))
    (fun f => reg_finrank_card (D f))
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun w₁ => ext_inner_left_basis V.toBasis fun w₂ => ?_
  change ⟪V w₂, (∑ z : ∀ f : F, Z f,
      (Complex.ofReal (∏ f : F, w f (z f))) •
        piTensorDensity (fun f => A f (z f)) (fun f => hA f (z f))) (V w₁)⟫_ℂ =
    ⟪V w₂, ((Complex.ofReal (∏ f : F, W f)) • piTensorDensity C hC) (V w₁)⟫_ℂ
  rw [sum_apply, inner_sum, smul_apply, inner_smul_right]
  simp only [V, piTensorBasis_apply, smul_apply, inner_smul_right,
    piDensity_inner, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun f z => (w f z : ℂ) *
    ⟪stdOrthonormalBasis ℂ (Register (D f)) (w₂ f),
      A f z (stdOrthonormalBasis ℂ (Register (D f)) (w₁ f))⟫_ℂ)]
  refine prod_congr rfl fun f _ => ?_
  have hf := congrArg (fun L : Register (D f) →L[ℂ] Register (D f) =>
    ⟪stdOrthonormalBasis ℂ (Register (D f)) (w₂ f),
      L (stdOrthonormalBasis ℂ (Register (D f)) (w₁ f))⟫_ℂ) (heq f)
  simpa only [sum_apply, inner_sum, smul_apply, inner_smul_right] using hf

end DependentTensor

section CollectAndOp
variable {F ι : Type} [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

def piCollectKet {D : F → ι → Type} [∀ f i, Fintype (D f i)]
    (ψ : ∀ f : F, PartySpace ι (D f)) :
    PartySpace ι (fun i => ∀ f : F, D f i) :=
  WithLp.toLp 2 fun d => ∏ f : F, ψ f (fun i => d i f)

def flipRestEquiv {D : F → ι → Type} (j : ι) :
    PiRest (fun i => ∀ f : F, D f i) j ≃ (∀ f : F, PiRest (D f) j) where
  toFun z f i := z i f
  invFun y i f := y f i
  left_inv _ := rfl
  right_inv _ := rfl

def piFlipEquiv {D : F → ι → Type} :
    (∀ i : ι, ∀ f : F, D f i) ≃ (∀ f : F, ∀ i : ι, D f i) where
  toFun x f i := x i f
  invFun y i f := y f i
  left_inv _ := rfl
  right_inv _ := rfl

theorem piCollect_unit {D : F → ι → Type} [∀ f i, Fintype (D f i)]
    (ψ : ∀ f : F, PartySpace ι (D f)) (hψ : ∀ f, ‖ψ f‖ = 1) :
    ‖piCollectKet ψ‖ = 1 := by
  have he : ⟪piCollectKet ψ, piCollectKet ψ⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, ← (piFlipEquiv (D := D)).symm.sum_comp
      (fun d : ∀ i, ∀ f, D f i => ⟪(piCollectKet ψ) d, (piCollectKet ψ) d⟫_ℂ)]
    have hterm (y : ∀ f, ∀ i, D f i) :
        ⟪(piCollectKet ψ) ((piFlipEquiv (D := D)).symm y),
          (piCollectKet ψ) ((piFlipEquiv (D := D)).symm y)⟫_ℂ =
        ∏ f, ⟪ψ f (y f), ψ f (y f)⟫_ℂ := by
      simp only [RCLike.inner_apply, piCollectKet, piFlipEquiv, Equiv.coe_fn_symm_mk,
        map_prod, prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun f yf => ⟪ψ f yf, ψ f yf⟫_ℂ)]
    refine prod_eq_one fun f _ => ?_
    have hf : (∑ yf : ∀ i, D f i, ⟪ψ f yf, ψ f yf⟫_ℂ) = ⟪ψ f, ψ f⟫_ℂ := by
      rw [PiLp.inner_apply]
    rw [hf, inner_self_eq_norm_sq_to_K, hψ f]
    simp
  have ht := norm_sq_eq_re_inner (𝕜 := ℂ) (piCollectKet ψ)
  rw [he, RCLike.one_re] at ht
  nlinarith [norm_nonneg (piCollectKet ψ)]

theorem piCollect_reduce_eq {D : F → ι → Type} [∀ f i, Fintype (D f i)]
    [∀ f i, DecidableEq (D f i)] (j : ι) (ψ : ∀ f : F, PartySpace ι (D f)) :
    piReduceTo j (piCollectKet ψ) =
      piTensorDensity (fun f => piReduceTo j (ψ f)) (fun f => piReduce_pos j (ψ f)) := by
  let V := piTensorBasis (fun f => stdOrthonormalBasis ℂ (Register (D f j)))
    (fun f => reg_finrank_card (D f j))
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun w₁ => ext_inner_left_basis V.toBasis fun w₂ => ?_
  change ⟪V w₂, piReduceTo j (piCollectKet ψ) (V w₁)⟫_ℂ =
    ⟪V w₂, piTensorDensity (fun f => piReduceTo j (ψ f)) (fun f => piReduce_pos j (ψ f)) (V w₁)⟫_ℂ
  simp only [V, piTensorBasis_apply, piDensity_inner]
  let u := fun f => stdOrthonormalBasis ℂ (Register (D f j)) (w₂ f)
  let v := fun f => stdOrthonormalBasis ℂ (Register (D f j)) (w₁ f)
  have hL := piReduce_inner j (piCollectKet ψ) (piTensorKet u) (piTensorKet v)
  rw [← (flipRestEquiv (D := D) j).symm.sum_comp] at hL
  have hslice (zf : ∀ f, PiRest (D f) j) :
      piSlice j (piCollectKet ψ) ((flipRestEquiv (D := D) j).symm zf) =
        piTensorKet (fun f => piSlice j (ψ f) (zf f)) := by
    ext a
    change (∏ f, ψ f (fun i =>
      splitFactorEquiv (fun i => ∀ f, D f i) j (a, (flipRestEquiv (D := D) j).symm zf) i f)) =
      ∏ f, ψ f (splitFactorEquiv (D f) j (a f, zf f))
    refine prod_congr rfl fun f _ => congrArg (ψ f) (funext fun i => ?_)
    by_cases hi : i = j
    · subst i; simp [splitFactorEquiv]
    · simp [splitFactorEquiv, hi, flipRestEquiv]
  simp_rw [hslice, piTensor_inner, ← prod_mul_distrib] at hL
  rw [← Fintype.prod_sum (fun f z =>
    ⟪piSlice j (ψ f) z, v f⟫_ℂ * ⟪u f, piSlice j (ψ f) z⟫_ℂ)] at hL
  exact hL.trans (prod_congr rfl fun f _ => (piReduce_inner j (ψ f) (u f) (v f)).symm)

def piTensorOp {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] (L : ∀ i, Register (α i) →L[ℂ] Register (β i)) :
    PartySpace ι α →L[ℂ] PartySpace ι β :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun d =>
      ∑ a : ∀ i, α i, x a * ∏ i, L i (EuclideanSpace.single (a i) 1) (d i)
    map_add' x y := by ext d; simp [add_mul, sum_add_distrib]
    map_smul' c x := by ext d; simp [mul_assoc, mul_sum] }

theorem piOp_ket {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] (L : ∀ i, Register (α i) →L[ℂ] Register (β i))
    (v : ∀ i, Register (α i)) :
    piTensorOp L (piTensorKet v) = piTensorKet (fun i => L i (v i)) := by
  ext d
  change (∑ a : ∀ i, α i, (∏ i, v i (a i)) *
      ∏ i, L i (EuclideanSpace.single (a i) 1) (d i)) =
    ∏ i, L i (v i) (d i)
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i ai => v i ai * L i (EuclideanSpace.single ai 1) (d i))]
  refine prod_congr rfl fun i _ => ?_
  have hv : v i = ∑ ai : α i, v i ai • EuclideanSpace.single ai 1 := by
    ext ai
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp [Finset.sum_apply]

theorem piOp_inner {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] (L₁ L₂ : ∀ i, Register (α i) →L[ℂ] Register (β i))
    (x y : PartySpace ι α) :
    ⟪piTensorOp L₁ x, piTensorOp L₂ y⟫_ℂ =
      ∑ a : ∀ i, α i, ∑ b : ∀ i, α i, conj (x a) * y b *
        ∏ i, ⟪EuclideanSpace.single (a i) 1,
          ((adjoint (L₁ i)).comp (L₂ i)) (EuclideanSpace.single (b i) 1)⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hexp (d : ∀ i, β i) :
      ⟪(piTensorOp L₁ x) d, (piTensorOp L₂ y) d⟫_ℂ =
        ∑ a : ∀ i, α i, ∑ b : ∀ i, α i, (conj (x a) * y b) *
          ∏ i, ⟪L₁ i (EuclideanSpace.single (a i) 1) (d i),
            L₂ i (EuclideanSpace.single (b i) 1) (d i)⟫_ℂ := by
    rw [RCLike.inner_apply]
    change (∑ b : ∀ i, α i, y b * ∏ i, L₂ i (EuclideanSpace.single (b i) 1) (d i)) *
      conj (∑ a : ∀ i, α i, x a * ∏ i, L₁ i (EuclideanSpace.single (a i) 1) (d i)) = _
    rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp only [map_mul, map_prod, RCLike.inner_apply]
    have hp : (∏ i, L₂ i (EuclideanSpace.single (b i) 1) (d i)) *
        (∏ i, conj (L₁ i (EuclideanSpace.single (a i) 1) (d i))) =
        ∏ i, (L₂ i (EuclideanSpace.single (b i) 1) (d i) *
          conj (L₁ i (EuclideanSpace.single (a i) 1) (d i))) :=
      prod_mul_distrib.symm
    linear_combination (conj (x a) * y b) * hp
  simp_rw [hexp]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum, ← Fintype.prod_sum (fun i di =>
    ⟪L₁ i (EuclideanSpace.single (a i) 1) di,
      L₂ i (EuclideanSpace.single (b i) 1) di⟫_ℂ)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [comp_apply, adjoint_inner_right, PiLp.inner_apply]

theorem piOp_norm_sq_eq_of_gram {α β γ : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]
    (L : ∀ i, Register (α i) →L[ℂ] Register (β i))
    (T : ∀ i, Register (α i) →L[ℂ] Register (γ i))
    (hgram : ∀ i, (adjoint (L i)).comp (L i) = (adjoint (T i)).comp (T i))
    (x : PartySpace ι α) :
    ‖piTensorOp L x‖ ^ 2 = ‖piTensorOp T x‖ ^ 2 := by
  have h : ⟪piTensorOp L x, piTensorOp L x⟫_ℂ = ⟪piTensorOp T x, piTensorOp T x⟫_ℂ := by
    rw [piOp_inner, piOp_inner]
    simp_rw [hgram]
  have h1 := norm_sq_eq_re_inner (𝕜 := ℂ) (piTensorOp L x)
  have h2 := norm_sq_eq_re_inner (𝕜 := ℂ) (piTensorOp T x)
  rw [h1, h2, h]

def piTensorChannel {Z α β : ι → Type}
    [∀ i, Fintype (Z i)] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    (M : ∀ i, Channel (Z i) (Register (α i)) (Register (β i))) :
    Channel (∀ i, Z i) (PartySpace ι α) (PartySpace ι β) where
  K z := piTensorOp (fun i => (M i).K (z i))
  complete := by
    apply complete_of_norms
    intro x
    have hsum : (∑ z : ∀ i, Z i,
        ⟪piTensorOp (fun i => (M i).K (z i)) x,
          piTensorOp (fun i => (M i).K (z i)) x⟫_ℂ) = ⟪x, x⟫_ℂ := by
      simp_rw [piOp_inner]
      rw [sum_comm]
      have hswap : (∑ a : ∀ i, α i, ∑ z : ∀ i, Z i, ∑ b : ∀ i, α i,
          conj (x a) * x b *
            ∏ i, ⟪EuclideanSpace.single (a i) 1,
              ((adjoint ((M i).K (z i))).comp ((M i).K (z i)))
                (EuclideanSpace.single (b i) 1)⟫_ℂ) =
          ∑ a : ∀ i, α i, ∑ b : ∀ i, α i, conj (x a) * x b *
            ∑ z : ∀ i, Z i, ∏ i, ⟪EuclideanSpace.single (a i) 1,
              ((adjoint ((M i).K (z i))).comp ((M i).K (z i)))
                (EuclideanSpace.single (b i) 1)⟫_ℂ := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
      rw [hswap]
      have hprod (a b : ∀ i, α i) :
          (∑ z : ∀ i, Z i, ∏ i, ⟪EuclideanSpace.single (a i) 1,
            ((adjoint ((M i).K (z i))).comp ((M i).K (z i)))
              (EuclideanSpace.single (b i) 1)⟫_ℂ) =
          if a = b then 1 else 0 := by
        rw [← Fintype.prod_sum (fun i zi =>
          ⟪EuclideanSpace.single (a i) 1,
            ((adjoint ((M i).K zi)).comp ((M i).K zi))
              (EuclideanSpace.single (b i) 1)⟫_ℂ)]
        have hi (i : ι) :
            (∑ zi : Z i, ⟪EuclideanSpace.single (a i) 1,
              ((adjoint ((M i).K zi)).comp ((M i).K zi))
                (EuclideanSpace.single (b i) 1)⟫_ℂ) =
            if a i = b i then 1 else 0 := by
          rw [← inner_sum, ← sum_apply, (M i).complete]
          change ⟪EuclideanSpace.single (a i) 1, EuclideanSpace.single (b i) 1⟫_ℂ = _
          rw [EuclideanSpace.inner_single_left]
          simp [PiLp.single_apply]
        simp_rw [hi]
        by_cases hab : a = b
        · subst hab; simp
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hab
          rw [ite_eq_right hab]
          exact prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
      simp_rw [hprod]
      have hdiag : (∑ a : ∀ i, α i, ∑ b : ∀ i, α i,
          conj (x a) * x b * (if a = b then (1 : ℂ) else 0)) =
          ∑ a : ∀ i, α i, conj (x a) * x a := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [hdiag, PiLp.inner_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply, mul_comm]
    have hre := congrArg RCLike.re hsum
    rw [map_sum] at hre
    simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

end CollectAndOp
end
end S7
