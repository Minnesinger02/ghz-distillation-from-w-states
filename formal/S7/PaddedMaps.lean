module

public import S7.OperatorFoundations

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section PaddedIsometryAndContractions

def padRegInl {D : Type} [Fintype D] :
    Register D →ₗᵢ[ℂ] Register (D ⊕ Fin 2) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun d => v d) (fun _ => 0))
  map_add' x y := by ext (d | k) <;> simp
  map_smul' c x := by ext (d | k) <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp

theorem gram_padded_isometry {D : Type} [Fintype D]
    (L : Qubit →L[ℂ] Register D) (A : Qubit →L[ℂ] Qubit)
    (hgram : (adjoint L).comp L = (adjoint A).comp A) :
    ∃ V : Qubit →ₗᵢ[ℂ] Register (D ⊕ Fin 2),
      V.toContinuousLinearMap.comp A = padRegInl.toContinuousLinearMap.comp L := by
  classical
  let I := Fin (Module.finrank ℂ Qubit)
  have hcard : Fintype.card I = Fintype.card (Fin 2) := by
    dsimp [I]; rw [Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
  let eI : I ≃ Fin 2 := Fintype.equivOfCardEq hcard
  let P := spectralData ((adjoint A).comp A) (adjoint_comp_nonneg A)
  have heig (i : I) : ((adjoint A).comp A) (P.e i) = (P.p i : ℂ) • P.e i :=
    (IsSelfAdjoint.of_nonneg (adjoint_comp_nonneg A)).isSymmetric.apply_eigenvectorBasis rfl i
  have hA_in (i k : I) :
      ⟪A (P.e i), A (P.e k)⟫_ℂ = if i = k then (P.p i : ℂ) else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint A).comp A) (P.e i), P.e k⟫_ℂ = _
    rw [heig i, inner_smul_left, Complex.conj_ofReal]
    by_cases h : i = k
    · subst h; simp [inner_self_eq_norm_sq_to_K, P.e.orthonormal.norm_eq_one]
    · simp [h, P.e.orthonormal.inner_eq_zero h]
  have hL_in (i k : I) :
      ⟪L (P.e i), L (P.e k)⟫_ℂ = if i = k then (P.p i : ℂ) else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint L).comp L) (P.e i), P.e k⟫_ℂ = _
    rw [hgram, comp_apply, adjoint_inner_left]
    exact hA_in i k
  let bVec : I → Register (D ⊕ Fin 2) := fun i =>
    if P.p i = 0 then EuclideanSpace.single (Sum.inr (eI i)) 1
    else padRegInl ((Complex.ofReal ((√(P.p i))⁻¹)) • L (P.e i))
  have hb_orth : Orthonormal ℂ bVec := by
    rw [orthonormal_iff_ite]
    intro i k
    dsimp only [bVec]
    by_cases hi0 : P.p i = 0 <;> by_cases hk0 : P.p k = 0
    · rw [ite_eq_left hi0, ite_eq_left hk0, EuclideanSpace.inner_single_left]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · rw [ite_eq_left hi0, ite_eq_right hk0, EuclideanSpace.inner_single_left]
      have hik : i ≠ k := fun h => hk0 (h ▸ hi0)
      simp [hik, padRegInl]
    · rw [ite_eq_right hi0, ite_eq_left hk0, EuclideanSpace.inner_single_right]
      have hik : i ≠ k := fun h => hi0 (h ▸ hk0)
      simp [hik, padRegInl]
    · rw [ite_eq_right hi0, ite_eq_right hk0, LinearIsometry.inner_map_map,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, hL_in i k]
      by_cases hik : i = k
      · subst hik
        have hp : 0 < P.p i := (P.nn i).lt_of_ne' hi0
        rw [ite_eq_left rfl, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hp.le, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
          Complex.ofReal_one, ite_eq_left rfl]
      · simp [hik]
  let S : Finset I := univ.filter (fun i => 0 < P.p i)
  let aSub : S → Qubit := fun i => (Complex.ofReal ((√(P.p i.1))⁻¹)) • A (P.e i.1)
  have haSub_orth : Orthonormal ℂ aSub := by
    rw [orthonormal_iff_ite]
    intro i k
    dsimp only [aSub]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hA_in i.1 k.1]
    by_cases hik : i = k
    · subst hik
      have hp : 0 < P.p i.1 := (mem_filter.mp i.2).2
      rw [ite_eq_left rfl, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hp.le, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
        Complex.ofReal_one, ite_eq_left rfl]
    · have hne : i.1 ≠ k.1 := fun h => hik (Subtype.ext h)
      simp [hik, hne]
  let Wsub : Submodule ℂ Qubit := Submodule.span ℂ (Set.range aSub)
  let Kperp := Fin (Module.finrank ℂ (Wsubᗮ))
  let qPerp := stdOrthonormalBasis ℂ (Wsubᗮ)
  let qFun : S ⊕ Kperp → Qubit := Sum.elim aSub (fun k => (qPerp k : Qubit))
  have hq_orth : Orthonormal ℂ qFun := by
    rw [orthonormal_iff_ite]
    rintro (i | k) (i' | k')
    · simpa [qFun] using orthonormal_iff_ite.mp haSub_orth i i'
    · simp only [qFun, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal Wsub (qPerp k').1).mp (qPerp k').2 (aSub i)
        (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [qFun, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal Wsub (qPerp k).1).mp (qPerp k).2
        (aSub i') (Submodule.subset_span ⟨i', rfl⟩))
    · simp only [qFun, Sum.elim_inr, Sum.inr.injEq, ← Submodule.coe_inner]
      exact orthonormal_iff_ite.mp qPerp.orthonormal k k'
  have hq_span : ⊤ ≤ Submodule.span ℂ (Set.range qFun) := by
    intro x _
    let w : Qubit := ∑ i : S, ⟪aSub i, x⟫_ℂ • aSub i
    have hw_mem : w ∈ Submodule.span ℂ (Set.range qFun) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hperp : x - w ∈ Wsubᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, x - w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i₀, rfl⟩
        rw [inner_sub_right]
        dsimp only [w]
        rw [inner_sum, sum_eq_single i₀]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, haSub_orth.norm_eq_one]; simp
        · intro i _ hi; rw [inner_smul_right, haSub_orth.inner_eq_zero hi.symm, mul_zero]
        · simp
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    have hrepr := qPerp.sum_repr ⟨x - w, hperp⟩
    have hdiff_eq : x - w = ∑ k : Kperp, (qPerp.repr ⟨x - w, hperp⟩ k) • qFun (Sum.inr k) := by
      simpa [qFun] using congrArg Subtype.val hrepr.symm
    have hdiff_mem : x - w ∈ Submodule.span ℂ (Set.range qFun) := by
      rw [hdiff_eq]
      exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
    rw [(add_sub_cancel w x).symm]
    exact Submodule.add_mem _ hw_mem hdiff_mem
  let qBasis : OrthonormalBasis (S ⊕ Kperp) ℂ Qubit := OrthonormalBasis.mk hq_orth hq_span
  have hq_apply (idx : S ⊕ Kperp) : qBasis idx = qFun idx :=
    OrthonormalBasis.coe_mk hq_orth hq_span ▸ rfl
  have hKcard : Fintype.card Kperp ≤ 2 := by
    have hcard_eq : Fintype.card (S ⊕ Kperp) = 2 := by
      have := qBasis.toBasis.indexEquiv (stdOrthonormalBasis ℂ Qubit).toBasis
      rw [Fintype.card_congr this, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin]
    rw [Fintype.card_sum] at hcard_eq
    omega
  let embK : Kperp ↪ Fin 2 :=
    (Fintype.equivFin Kperp).toEmbedding.trans (Fin.castLEEmb hKcard)
  let tFun : S ⊕ Kperp → Register (D ⊕ Fin 2) := fun idx =>
    match idx with
    | Sum.inl i => bVec i.1
    | Sum.inr k => EuclideanSpace.single (Sum.inr (embK k)) 1
  have ht_orth : Orthonormal ℂ tFun := by
    rw [orthonormal_iff_ite]
    rintro (i | k) (i' | k')
    · dsimp only [tFun]
      have hne0 : P.p i.1 ≠ 0 := ((mem_filter.mp i.2).2).ne'
      have hne0' : P.p i'.1 ≠ 0 := ((mem_filter.mp i'.2).2).ne'
      have := orthonormal_iff_ite.mp hb_orth i.1 i'.1
      by_cases hii : i = i'
      · subst hii; simpa using this
      · have hval : i.1 ≠ i'.1 := fun h => hii (Subtype.ext h)
        simpa [hii, hval] using this
    · dsimp only [tFun, bVec]
      have hne0 : P.p i.1 ≠ 0 := ((mem_filter.mp i.2).2).ne'
      rw [ite_eq_right hne0, EuclideanSpace.inner_single_right]
      simp [padRegInl]
    · dsimp only [tFun, bVec]
      have hne0' : P.p i'.1 ≠ 0 := ((mem_filter.mp i'.2).2).ne'
      rw [ite_eq_right hne0', EuclideanSpace.inner_single_left]
      simp [padRegInl]
    · dsimp only [tFun]
      rw [EuclideanSpace.inner_single_left]
      by_cases hkk : k = k'
      · subst hkk; simp
      · simp [hkk]
  let Vlin : Qubit →ₗ[ℂ] Register (D ⊕ Fin 2) :=
    qBasis.toBasis.constr ℂ tFun
  have hV_norm (u : Qubit) : ‖Vlin u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hexp_u := (qBasis.sum_repr u).symm
    have hVu : Vlin u = ∑ idx : S ⊕ Kperp, (qBasis.repr u idx) • tFun idx := by
      conv_lhs => rw [hexp_u, map_sum]
      refine sum_congr rfl fun idx _ => ?_
      rw [map_smul]
      change (qBasis.repr u idx) • (qBasis.toBasis.constr ℂ tFun (qBasis.toBasis idx)) = _
      rw [Module.Basis.constr_basis]
    have hinner : ⟪Vlin u, Vlin u⟫_ℂ = ⟪u, u⟫_ℂ := by
      conv_rhs => rw [hexp_u]
      rw [hVu, sum_inner, sum_inner]
      refine sum_congr rfl fun idx _ => ?_
      rw [inner_sum, inner_sum]
      rw [sum_eq_single idx, sum_eq_single idx]
      · rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          ht_orth.norm_eq_one, qBasis.orthonormal.norm_eq_one]
      · intro idx' _ hne
        rw [inner_smul_left, inner_smul_right, qBasis.orthonormal.inner_eq_zero hne.symm,
          mul_zero, mul_zero]
      · simp
      · intro idx' _ hne
        rw [inner_smul_left, inner_smul_right, ht_orth.inner_eq_zero hne.symm,
          mul_zero, mul_zero]
      · simp
    have hre := congrArg RCLike.re hinner
    simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre
  let V : Qubit →ₗᵢ[ℂ] Register (D ⊕ Fin 2) :=
    { toLinearMap := Vlin, norm_map' := hV_norm }
  refine ⟨V, ?_⟩
  apply ContinuousLinearMap.coe_injective
  refine P.e.toBasis.ext fun i => ?_
  change Vlin (A (P.e i)) = padRegInl (L (P.e i))
  by_cases hi : 0 < P.p i
  · let isub : S := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hsq : √(P.p i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
    have hAe : A (P.e i) = (Complex.ofReal (√(P.p i))) • qBasis (Sum.inl isub) := by
      rw [hq_apply]
      dsimp only [qFun, Sum.elim_inl, aSub, isub]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_smul]
    rw [hAe, map_smul]
    change (Complex.ofReal (√(P.p i))) •
        (qBasis.toBasis.constr ℂ tFun (qBasis.toBasis (Sum.inl isub))) = _
    rw [Module.Basis.constr_basis]
    dsimp only [tFun, bVec, isub]
    rw [ite_eq_right hi.ne', ← LinearIsometry.map_smul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_smul]
  · have hp0 : P.p i = 0 := le_antisymm (not_lt.mp hi) (P.nn i)
    have hA0 : A (P.e i) = 0 :=
      (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa [hp0] using hA_in i i)
    have hL0 : L (P.e i) = 0 :=
      (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa [hp0] using hL_in i i)
    rw [hA0, hL0, map_zero, map_zero]

theorem padded_branch_isometry {r : ℕ} {X E : Fin r → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) Qubit (E i)) (K : ∀ i, QR (X i))
    (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
      (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x))
    (s : PhaseState (Fin r)) (y : ∀ i, X i) (hpos : 0 < pureFactorProb M s y) :
    ∃ V : ∀ i : Fin r, Qubit →ₗᵢ[ℂ] Register (BasisIdx (E i) ⊕ Fin 2),
      piTensorOp (fun i => padRegInl (D := BasisIdx (E i)).toContinuousLinearMap)
        (pureFactorPost M s y) =
      piTensorOp (fun i => (V i).toContinuousLinearMap)
        (phaseKet (stageState K s y)) := by
  have hV : ∀ i : Fin r, ∃ V : Qubit →ₗᵢ[ℂ] Register (BasisIdx (E i) ⊕ Fin 2),
      V.toContinuousLinearMap.comp (triangular (K i).toTri (y i)) =
        padRegInl.toContinuousLinearMap.comp (toRegOp ((M i).K (y i))) :=
    fun i => gram_padded_isometry (toRegOp ((M i).K (y i)))
      (triangular (K i).toTri (y i)) ((toRegOp_gram _).trans (hgram i (y i)))
  choose V hV_eq using hV
  refine ⟨V, ?_⟩
  have hp_eq : pureFactorProb M s y = stageProb K s y := pureFactorProb_eq M s K hgram y
  unfold pureFactorPost
  rw [ite_eq_right hpos.ne', map_smul]
  have hraw : piTensorOp (fun i => padRegInl (D := BasisIdx (E i)).toContinuousLinearMap)
      (pureFactorRaw M s y) =
      (↑(√(stageProb K s y)) : ℂ) •
        piTensorOp (fun i => (V i).toContinuousLinearMap) (phaseKet (stageState K s y)) := by
    unfold pureFactorRaw
    have hc1 := congrArg (fun T => T (phaseKet s))
      (piTensorOp_comp (fun i => padRegInl (D := BasisIdx (E i)).toContinuousLinearMap)
        (fun i => toRegOp ((M i).K (y i))))
    dsimp only [comp_apply] at hc1
    rw [hc1]
    have hfn : (fun i => padRegInl.toContinuousLinearMap.comp (toRegOp ((M i).K (y i)))) =
        (fun i => (V i).toContinuousLinearMap.comp (triangular (K i).toTri (y i))) :=
      funext fun i => (hV_eq i).symm
    rw [hfn]
    have hc2 := congrArg (fun T => T (phaseKet s))
      (piTensorOp_comp (fun i => (V i).toContinuousLinearMap)
        (fun i => triangular (K i).toTri (y i)))
    dsimp only [comp_apply] at hc2
    rw [← hc2, stageOp_ket, map_smul]
  rw [hraw, hp_eq, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp_eq ▸ hpos)).ne', Complex.ofReal_one, one_smul]

theorem gram_contraction_factor {D : Type} [Fintype D]
    (L : Qubit →L[ℂ] Register D) (A : Qubit →L[ℂ] Qubit)
    (hgram : (adjoint L).comp L = (adjoint A).comp A) :
    ∃ W : Qubit →L[ℂ] Register D,
      W.comp A = L ∧ ∀ u : Qubit, ‖W u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  let I := Fin (Module.finrank ℂ Qubit)
  let P := spectralData ((adjoint A).comp A) (adjoint_comp_nonneg A)
  have heig (i : I) : ((adjoint A).comp A) (P.e i) = (P.p i : ℂ) • P.e i :=
    (IsSelfAdjoint.of_nonneg (adjoint_comp_nonneg A)).isSymmetric.apply_eigenvectorBasis rfl i
  have hA_in (i k : I) :
      ⟪A (P.e i), A (P.e k)⟫_ℂ = if i = k then (P.p i : ℂ) else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint A).comp A) (P.e i), P.e k⟫_ℂ = _
    rw [heig i, inner_smul_left, Complex.conj_ofReal]
    by_cases h : i = k
    · subst h; simp [inner_self_eq_norm_sq_to_K, P.e.orthonormal.norm_eq_one]
    · simp [h, P.e.orthonormal.inner_eq_zero h]
  have hL_in (i k : I) :
      ⟪L (P.e i), L (P.e k)⟫_ℂ = if i = k then (P.p i : ℂ) else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint L).comp L) (P.e i), P.e k⟫_ℂ = _
    rw [hgram, comp_apply, adjoint_inner_left]
    exact hA_in i k
  let S : Finset I := univ.filter (fun i => 0 < P.p i)
  let W : Qubit →L[ℂ] Register D :=
    ∑ i ∈ S, (Complex.ofReal ((P.p i)⁻¹)) • rankOne ℂ (L (P.e i)) (A (P.e i))
  refine ⟨W, ?_, ?_⟩
  · apply ContinuousLinearMap.coe_injective
    refine P.e.toBasis.ext fun k => ?_
    change W (A (P.e k)) = L (P.e k)
    dsimp only [W]
    rw [sum_apply]
    by_cases hk : k ∈ S
    · have hpk : 0 < P.p k := (mem_filter.mp hk).2
      rw [sum_eq_single k]
      · simp only [smul_apply, rankOne_apply, hA_in k k, ↓reduceIte, smul_smul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hpk.ne', Complex.ofReal_one, one_smul]
      · intro i _ hik
        simp [rankOne_apply, hA_in i k, hik]
      · intro hnk; exact (hnk hk).elim
    · have hp0 : P.p k = 0 := le_antisymm (not_lt.mp fun h => hk (mem_filter.mpr ⟨mem_univ k, h⟩)) (P.nn k)
      have hL0 : L (P.e k) = 0 :=
        (inner_self_eq_zero (𝕜 := ℂ)).mp (by simpa [hp0] using hL_in k k)
      rw [hL0]
      refine sum_eq_zero fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [rankOne_apply, hA_in i k, hik]
  · intro u
    let uProj : Qubit :=
      ∑ i ∈ S, ((Complex.ofReal ((P.p i)⁻¹)) * ⟪A (P.e i), u⟫_ℂ) • A (P.e i)
    have hW_in : ⟪W u, W u⟫_ℂ =
        ∑ i ∈ S, (Complex.ofReal ((P.p i)⁻¹)) * (conj ⟪A (P.e i), u⟫_ℂ * ⟪A (P.e i), u⟫_ℂ) := by
      dsimp only [W]
      rw [sum_apply, sum_inner]
      refine sum_congr rfl fun i hi => ?_
      have hpi : 0 < P.p i := (mem_filter.mp hi).2
      rw [inner_sum, sum_eq_single i]
      · simp only [smul_apply, rankOne_apply, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hL_in i i, ↓reduceIte]
        have hinv : Complex.ofReal ((P.p i)⁻¹) * Complex.ofReal ((P.p i)⁻¹) * (P.p i : ℂ) =
            Complex.ofReal ((P.p i)⁻¹) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc,
            inv_mul_cancel₀ hpi.ne', mul_one]
        linear_combination (conj ⟪A (P.e i), u⟫_ℂ * ⟪A (P.e i), u⟫_ℂ) * hinv
      · intro k _ hki
        simp [smul_apply, rankOne_apply, inner_smul_left, inner_smul_right,
          hL_in i k, Ne.symm hki]
      · intro hni; exact (hni hi).elim
    have hP_in : ⟪uProj, uProj⟫_ℂ = ⟪W u, W u⟫_ℂ := by
      rw [hW_in]
      dsimp only [uProj]
      rw [sum_inner]
      refine sum_congr rfl fun i hi => ?_
      have hpi : 0 < P.p i := (mem_filter.mp hi).2
      rw [inner_sum, sum_eq_single i]
      · simp only [inner_smul_left, inner_smul_right, map_mul, Complex.conj_ofReal,
          hA_in i i, ↓reduceIte]
        have hinv : Complex.ofReal ((P.p i)⁻¹) * Complex.ofReal ((P.p i)⁻¹) * (P.p i : ℂ) =
            Complex.ofReal ((P.p i)⁻¹) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc,
            inv_mul_cancel₀ hpi.ne', mul_one]
        linear_combination (conj ⟪A (P.e i), u⟫_ℂ * ⟪A (P.e i), u⟫_ℂ) * hinv
      · intro k _ hki
        simp [inner_smul_left, inner_smul_right, hA_in i k, Ne.symm hki]
      · intro hni; exact (hni hi).elim
    have hPu_in : ⟪uProj, u⟫_ℂ = ⟪W u, W u⟫_ℂ := by
      rw [hW_in]
      dsimp only [uProj]
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      simp only [inner_smul_left, map_mul, Complex.conj_ofReal]
      ring
    have huP_in : ⟪u, uProj⟫_ℂ = ⟪W u, W u⟫_ℂ := by
      rw [← conj_inner_symm, hPu_in, ← hP_in, conj_inner_symm]
    have hdiff : ⟪u - uProj, u - uProj⟫_ℂ = ⟪u, u⟫_ℂ - ⟪W u, W u⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hPu_in, huP_in, hP_in]
      ring
    have hnn : 0 ≤ ‖u - uProj‖ ^ 2 := sq_nonneg _
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hdiff, map_sub,
      ← norm_sq_eq_re_inner (𝕜 := ℂ) u, ← norm_sq_eq_re_inner (𝕜 := ℂ) (W u)] at hnn
    linarith

theorem defectOp_nonneg {D : Type} [Fintype D]
    (W : Qubit →L[ℂ] Register D) (hW : ∀ v : Qubit, ‖W v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    0 ≤ (1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro y
  have hy : ⟪((1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W) y, y⟫_ℂ =
      Complex.ofReal (‖y‖ ^ 2 - ‖W y‖ ^ 2) := by
    rw [sub_apply, inner_sub_left, one_apply_eq_self, comp_apply, adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_sub]
  change ↑(RCLike.re ⟪((1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W) y, y⟫_ℂ) =
      ⟪((1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W) y, y⟫_ℂ ∧
    0 ≤ RCLike.re ⟪((1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W) y, y⟫_ℂ
  rw [hy]
  exact ⟨rfl, sub_nonneg.mpr (hW y)⟩

def defectSqrt {D : Type} [Fintype D]
    (W : Qubit →L[ℂ] Register D) (hW : ∀ v : Qubit, ‖W v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    Qubit →L[ℂ] Qubit :=
  sqrtOp ((1 : Qubit →L[ℂ] Qubit) - (adjoint W).comp W) (defectOp_nonneg W hW)

theorem defectSqrt_complete {D : Type} [Fintype D]
    (W : Qubit →L[ℂ] Register D) (hW : ∀ v : Qubit, ‖W v‖ ^ 2 ≤ ‖v‖ ^ 2) :
    (adjoint W).comp W + (adjoint (defectSqrt W hW)).comp (defectSqrt W hW) = 1 := by
  unfold defectSqrt
  rw [sqrtOp_selfAdjoint, sqrtOp_sq]
  abel

theorem qubits_slices_norm {r : ℕ} (k : Fin r) (ξ : Qubits (Fin r)) :
    ‖ξ‖ ^ 2 = ∑ z : Rest k Bit, ‖slice k ξ z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [← (Equiv.funSplitAt k Bit).symm.sum_comp (fun x : Fin r → Bit => ‖ξ x‖ ^ 2),
    Fintype.sum_prod_type, sum_comm]
  rfl

theorem atSite_contraction {r : ℕ} (k : Fin r) (H : Qubit →L[ℂ] Qubit)
    (hH : ∀ v : Qubit, ‖H v‖ ^ 2 ≤ ‖v‖ ^ 2) (ξ : Qubits (Fin r)) :
    ‖atSite k H ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [qubits_slices_norm k (atSite k H ξ), qubits_slices_norm k ξ]
  refine sum_le_sum fun z _ => ?_
  rw [slice_at]
  exact hH (slice k ξ z)

theorem piTensorOp_qubits_contraction {r : ℕ}
    (H : Fin r → Qubit →L[ℂ] Qubit)
    (hH : ∀ k v, ‖H k v‖ ^ 2 ≤ ‖v‖ ^ 2) (ξ : Qubits (Fin r)) :
    ‖piTensorOp H ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have hpref : ∀ (m : ℕ), m ≤ r →
      ‖piTensorOp (fun k : Fin r => if k.val < m then H k else 1) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, piOp_id_qubits, le_rfl]
    | succ m ih =>
      intro hm
      have hlt : m < r := Nat.lt_of_succ_le hm
      let Lm : Fin r → Qubit →L[ℂ] Qubit := fun k => if k.val < m then H k else 1
      have hLm : Lm ⟨m, hlt⟩ = 1 := ite_eq_right (Nat.lt_irrefl m)
      have hstep : piTensorOp (fun k : Fin r => if k.val < m + 1 then H k else 1) ξ =
          atSite ⟨m, hlt⟩ (H ⟨m, hlt⟩) (piTensorOp Lm ξ) := by
        rw [atSite_piTensorOp ⟨m, hlt⟩ (H ⟨m, hlt⟩) Lm hLm ξ]
        refine congrArg (fun G => piTensorOp G ξ) (funext fun k => ?_)
        by_cases hk : k = ⟨m, hlt⟩
        · subst hk; simp [Nat.lt_succ_self m]
        · rw [Function.update_of_ne hk]
          have hne : k.val ≠ m := fun hv => hk (Fin.ext hv)
          by_cases hkm : k.val < m
          · simp [Lm, hkm, Nat.lt_succ_of_lt hkm]
          · have hkm1 : ¬ k.val < m + 1 := fun h =>
              hkm (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne)
            simp [Lm, hkm, hkm1]
      rw [hstep]
      exact (atSite_contraction ⟨m, hlt⟩ (H ⟨m, hlt⟩) (hH ⟨m, hlt⟩) _).trans (ih (le_of_lt hlt))
  have hall : (fun k : Fin r => if k.val < r then H k else 1) = H := by
    funext k; exact ite_eq_left k.isLt
  simpa only [hall] using hpref r le_rfl

theorem contraction_defect_annihilates {r : ℕ} {D : Fin r → Type} [∀ k, Fintype (D k)]
    (W : ∀ k : Fin r, Qubit →L[ℂ] Register (D k))
    (hW : ∀ k v, ‖W k v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (s : PhaseState (Fin r))
    (hunit : ‖piTensorOp W (phaseKet s)‖ = 1) (i : Fin r) :
    atSite i (defectSqrt (W i) (hW i)) (phaseKet s) = 0 := by
  let H : Fin r → Qubit →L[ℂ] Qubit :=
    fun k => sqrtOp ((adjoint (W k)).comp (W k)) (adjoint_comp_nonneg (W k))
  have hgram : ∀ k, (adjoint (W k)).comp (W k) = (adjoint (H k)).comp (H k) := by
    intro k; dsimp only [H]; rw [sqrtOp_selfAdjoint, sqrtOp_sq]
  have hH_norm (k : Fin r) (v : Qubit) : ‖H k v‖ ^ 2 = ‖W k v‖ ^ 2 := by
    have h1 := congrArg (fun T : Qubit →L[ℂ] Qubit => RCLike.re ⟪T v, v⟫_ℂ) (hgram k)
    simpa only [comp_apply, adjoint_inner_left, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using h1.symm
  have hH_contr (k : Fin r) (v : Qubit) : ‖H k v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (hH_norm k v).trans_le (hW k v)
  let G : Fin r → Qubit →L[ℂ] Qubit := Function.update H i 1
  have hG_contr (k : Fin r) (v : Qubit) : ‖G k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    dsimp only [G]
    by_cases hki : k = i
    · subst hki; rw [Function.update_self]; exact le_rfl
    · rw [Function.update_of_ne hki]; exact hH_contr k v
  have hfact : piTensorOp H (phaseKet s) =
      piTensorOp G (atSite i (H i) (phaseKet s)) := by
    have h1 : atSite i (H i) (phaseKet s) =
        piTensorOp (Function.update (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) i (H i))
          (phaseKet s) := by
      rw [← atSite_piTensorOp i (H i) (fun _ => 1) rfl (phaseKet s), piOp_id_qubits]
    rw [h1]
    have hc := congrArg (fun T => T (phaseKet s))
      (piTensorOp_comp G (Function.update (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) i (H i)))
    dsimp only [comp_apply] at hc
    rw [hc]
    refine congrArg (fun F => piTensorOp F (phaseKet s)) (funext fun k => ?_)
    by_cases hki : k = i
    · subst hki; simp [G]; rfl
    · simp [G, hki]; rfl
  have h1le : 1 ≤ ‖atSite i (H i) (phaseKet s)‖ ^ 2 := by
    have heq1 : ‖piTensorOp H (phaseKet s)‖ ^ 2 = 1 := by
      rw [← piOp_norm_sq_eq_of_gram W H hgram, hunit, one_pow]
    rw [← heq1, hfact]
    exact piTensorOp_qubits_contraction G hG_contr _
  let R := defectSqrt (W i) (hW i)
  have hpyth (v : Qubit) : ‖H i v‖ ^ 2 + ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hc := congrArg (fun T : Qubit →L[ℂ] Qubit => RCLike.re ⟪T v, v⟫_ℂ)
      (defectSqrt_complete (W i) (hW i))
    rw [add_apply, inner_add_left, map_add, one_apply_eq_self,
      comp_apply, adjoint_inner_left, comp_apply, adjoint_inner_left,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ),
      ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hc
    rw [hH_norm i v]
    exact hc
  have hsum1 : ‖atSite i (H i) (phaseKet s)‖ ^ 2 + ‖atSite i R (phaseKet s)‖ ^ 2 = 1 := by
    rw [qubits_slices_norm i (atSite i (H i) (phaseKet s)),
      qubits_slices_norm i (atSite i R (phaseKet s)), ← sum_add_distrib]
    have hs : (∑ z : Rest i Bit,
        (‖slice i (atSite i (H i) (phaseKet s)) z‖ ^ 2 +
          ‖slice i (atSite i R (phaseKet s)) z‖ ^ 2)) =
        ∑ z : Rest i Bit, ‖slice i (phaseKet s) z‖ ^ 2 := by
      refine sum_congr rfl fun z _ => ?_
      rw [slice_at, slice_at, hpyth]
    rw [hs, ← qubits_slices_norm i (phaseKet s), phase_unit s, one_pow]
  have hR0 : ‖atSite i R (phaseKet s)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hR0)

end PaddedIsometryAndContractions

end
end S7
