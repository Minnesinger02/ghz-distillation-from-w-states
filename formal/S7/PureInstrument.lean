module

public import S7.Triangular
public import S7.SalekWinter
public import S7.LocalData

/-! Reduction of arbitrary finite-dimensional Hilbert-space pure
instruments on qubits to triangular QR instruments with identical
Gram operators and conditional von Neumann entropies. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

theorem sandwich_nonneg {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : H →L[ℂ] E) {ρ : H →L[ℂ] H} (hρ : 0 ≤ ρ) :
    0 ≤ A.comp (ρ.comp (adjoint A)) :=
  nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hρ).conj_adjoint A)

theorem comp_adjoint_nonneg {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : H →L[ℂ] E) : 0 ≤ T.comp (adjoint T) := by
  have h1 : (0 : H →L[ℂ] H) ≤ 1 := by
    rw [nonneg_iff_isPositive]
    exact isPositive_one
  have h1eq : (1 : H →L[ℂ] H).comp (adjoint T) = adjoint T := rfl
  rw [← h1eq]
  exact sandwich_nonneg T h1

theorem adjoint_comp_nonneg {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : H →L[ℂ] E) : 0 ≤ (adjoint T).comp T := by
  simpa only [adjoint_adjoint] using comp_adjoint_nonneg (adjoint T)

theorem adjoint_mul_vonNeumann {H E : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] E) :
    vonNeumann (T.comp (adjoint T)) (comp_adjoint_nonneg T) =
      vonNeumann ((adjoint T).comp T) (adjoint_comp_nonneg T) := by
  let M₁ := T.comp (adjoint T)
  let M₂ := (adjoint T).comp T
  let I := Fin (Module.finrank ℂ H)
  let P := spectralData M₂ (adjoint_comp_nonneg T)
  have heig (i : I) : M₂ (P.e i) = (P.p i : ℂ) • P.e i :=
    (IsSelfAdjoint.of_nonneg (adjoint_comp_nonneg T)).isSymmetric.apply_eigenvectorBasis rfl i
  have hinner (i k : I) :
      ⟪T (P.e i), T (P.e k)⟫_ℂ = if i = k then (P.p i : ℂ) else 0 := by
    rw [← adjoint_inner_left]
    change ⟪M₂ (P.e i), P.e k⟫_ℂ = _
    rw [heig i, inner_smul_left, Complex.conj_ofReal]
    by_cases h : i = k
    · subst k
      simp [inner_self_eq_norm_sq_to_K, P.e.orthonormal.norm_eq_one]
    · simp [h, P.e.orthonormal.inner_eq_zero h]
  have hzero (i : I) (hi : P.p i = 0) : T (P.e i) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa [hi] using hinner i i
  let S : Finset I := univ.filter (fun i => 0 < P.p i)
  let v : S → E := fun i => (Complex.ofReal ((√(P.p i.1))⁻¹)) • T (P.e i.1)
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i k
    dsimp only [v]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hinner]
    by_cases hik : i = k
    · subst k
      have hp : 0 < P.p i.1 := (mem_filter.mp i.2).2
      have hsq : √(P.p i.1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      simp only [↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
      have hr : (√(P.p i.1))⁻¹ * (√(P.p i.1))⁻¹ * P.p i.1 = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
      rw [hr, Complex.ofReal_one]
    · have hne : i.1 ≠ k.1 := fun h => hik (Subtype.ext h)
      simp [hik, hne]
  let W : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  let K := Fin (Module.finrank ℂ (Wᗮ))
  let bPerp := stdOrthonormalBasis ℂ (Wᗮ)
  let bFun : S ⊕ K → E := Sum.elim v (fun k => (bPerp k : E))
  have hb_orth : Orthonormal ℂ bFun := by
    rw [orthonormal_iff_ite]
    rintro (i | k) (i' | k')
    · simpa [bFun] using orthonormal_iff_ite.mp hv_orth i i'
    · simp only [bFun, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (Submodule.mem_orthogonal W (bPerp k').1).mp (bPerp k').2 (v i)
        (Submodule.subset_span ⟨i, rfl⟩)
    · simp only [bFun, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal W (bPerp k).1).mp (bPerp k).2
        (v i') (Submodule.subset_span ⟨i', rfl⟩))
    · simp only [bFun, Sum.elim_inr, Sum.inr.injEq, ← Submodule.coe_inner]
      exact orthonormal_iff_ite.mp bPerp.orthonormal k k'
  have hb_span : ⊤ ≤ Submodule.span ℂ (Set.range bFun) := by
    intro x _
    let w : E := ∑ i : S, ⟪v i, x⟫_ℂ • v i
    have hw_mem : w ∈ Submodule.span ℂ (Set.range bFun) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have hperp : x - w ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, x - w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i₀, rfl⟩
        rw [inner_sub_right]
        dsimp only [w]
        rw [inner_sum]
        have hs : (∑ i : S, ⟪v i₀, ⟪v i, x⟫_ℂ • v i⟫_ℂ) = ⟪v i₀, x⟫_ℂ := by
          rw [sum_eq_single i₀]
          · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv_orth.norm_eq_one]
            simp
          · intro i _ hi
            rw [inner_smul_right, hv_orth.inner_eq_zero hi.symm, mul_zero]
          · simp
        rw [hs, sub_self]
      · simp
      · intro a b _ _ ha hb
        rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha
        rw [inner_smul_left, ha, mul_zero]
    have hrepr := bPerp.sum_repr ⟨x - w, hperp⟩
    have hdiff_eq : x - w = ∑ k : K, (bPerp.repr ⟨x - w, hperp⟩ k) • bFun (Sum.inr k) := by
      simpa [bFun] using congrArg Subtype.val hrepr.symm
    have hdiff_mem : x - w ∈ Submodule.span ℂ (Set.range bFun) := by
      rw [hdiff_eq]
      exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
    have hx_eq : x = w + (x - w) := (add_sub_cancel w x).symm
    rw [hx_eq]
    exact Submodule.add_mem _ hw_mem hdiff_mem
  let b : OrthonormalBasis (S ⊕ K) ℂ E := OrthonormalBasis.mk hb_orth hb_span
  have hb_apply (idx : S ⊕ K) : b idx = bFun idx := OrthonormalBasis.coe_mk hb_orth hb_span ▸ rfl
  have hM₁_expand (x : E) :
      M₁ x = ∑ i : S, ((P.p i.1 : ℂ) * ⟪v i, x⟫_ℂ) • v i := by
    change T (adjoint T x) = _
    rw [← P.e.sum_repr (adjoint T x), map_sum]
    have hterm (i : I) :
        T ((P.e.repr (adjoint T x) i) • P.e i) = ⟪T (P.e i), x⟫_ℂ • T (P.e i) := by
      rw [P.e.repr_apply_apply, map_smul, ← adjoint_inner_right]
    simp_rw [hterm]
    rw [← sum_filter_add_sum_filter_not univ (fun i : I => 0 < P.p i)]
    have hnot : (∑ i ∈ univ.filter (fun i : I => ¬ 0 < P.p i),
        ⟪T (P.e i), x⟫_ℂ • T (P.e i)) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hp0 : P.p i = 0 := le_antisymm (not_lt.mp (mem_filter.mp hi).2) (P.nn i)
      rw [hzero i hp0, inner_zero_left, zero_smul]
    rw [hnot, add_zero]
    change (∑ i ∈ S, ⟪T (P.e i), x⟫_ℂ • T (P.e i)) = _
    rw [← sum_attach S]
    refine sum_congr rfl fun i _ => ?_
    have hp : 0 < P.p i.1 := (mem_filter.mp i.2).2
    have hsq : √(P.p i.1) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hTe : T (P.e i.1) = (Complex.ofReal (√(P.p i.1))) • v i := by
      dsimp only [v]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq, Complex.ofReal_one, one_smul]
    rw [hTe, inner_smul_left, Complex.conj_ofReal, smul_smul]
    congr 1
    have hs : (Complex.ofReal (√(P.p i.1)) * ⟪v i, x⟫_ℂ) * Complex.ofReal (√(P.p i.1)) =
        (Complex.ofReal (√(P.p i.1) * √(P.p i.1))) * ⟪v i, x⟫_ℂ := by
      rw [Complex.ofReal_mul]; ring
    rw [hs, Real.mul_self_sqrt hp.le]
  let q : S ⊕ K → ℝ := Sum.elim (fun i : S => P.p i.1) (fun _ => 0)
  have hM₁_eig (idx : S ⊕ K) : M₁ (b idx) = (q idx : ℂ) • b idx := by
    rw [hb_apply, hM₁_expand]
    cases idx with
    | inl i₀ =>
      dsimp only [bFun, q, Sum.elim_inl]
      rw [sum_eq_single i₀]
      · simp [inner_self_eq_norm_sq_to_K, hv_orth.norm_eq_one]
      · intro i _ hi
        simp [hv_orth.inner_eq_zero hi]
      · simp
    | inr k₀ =>
      dsimp only [bFun, q, Sum.elim_inr]
      rw [Complex.ofReal_zero, zero_smul]
      refine sum_eq_zero fun i _ => ?_
      have ho : ⟪v i, (bPerp k₀ : E)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal W (bPerp k₀).1).mp (bPerp k₀).2 (v i)
          (Submodule.subset_span ⟨i, rfl⟩)
      simp [ho]
  let Q : EigenData E (S ⊕ K) := {
    e := b
    p := q
    nn := by rintro (i | _); exact P.nn i.1; exact le_rfl }
  have hobs : obs (spectralData M₁ (comp_adjoint_nonneg T)) = obs Q := by
    rw [spectral_obs]
    funext A
    exact trace_diagonal M₁ b q hM₁_eig A
  unfold vonNeumann
  change vEntropy (spectralData M₁ (comp_adjoint_nonneg T)) = vEntropy P
  rw [same_obs_entropy _ Q hobs]
  unfold vEntropy
  rw [Fintype.sum_sum_type]
  have hkr : (∑ x : K, negMulLog (Q.p (Sum.inr x))) = 0 := by
    simp [Q, q]
  rw [hkr, add_zero]
  change (∑ i ∈ S.attach, negMulLog (P.p i.1)) = ∑ i : I, negMulLog (P.p i)
  rw [sum_attach S (fun i => negMulLog (P.p i))]
  symm
  rw [← sum_filter_add_sum_filter_not univ (fun i : I => 0 < P.p i)]
  have hnot : (∑ i ∈ univ.filter (fun i : I => ¬ 0 < P.p i), negMulLog (P.p i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hp0 : P.p i = 0 := le_antisymm (not_lt.mp (mem_filter.mp hi).2) (P.nn i)
    simp [hp0]
  change (∑ i ∈ S, negMulLog (P.p i)) + _ = _
  rw [hnot, add_zero]

def sqrtOp {D : Type} [Fintype D] (ρ : Register D →L[ℂ] Register D) (hρ : 0 ≤ ρ) :
    Register D →L[ℂ] Register D :=
  spectralSum (fun i => √((spectralData ρ hρ).p i)) (spectralData ρ hρ).e

theorem sqrtOp_selfAdjoint {D : Type} [Fintype D]
    (ρ : Register D →L[ℂ] Register D) (hρ : 0 ≤ ρ) :
    adjoint (sqrtOp ρ hρ) = sqrtOp ρ hρ := by
  unfold sqrtOp spectralSum
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← star_eq_adjoint, star_smul, RCLike.star_def, Complex.conj_ofReal,
    star_eq_adjoint, adjoint_rankOne]

theorem sqrtOp_sq {D : Type} [Fintype D]
    (ρ : Register D →L[ℂ] Register D) (hρ : 0 ≤ ρ) :
    (sqrtOp ρ hρ).comp (sqrtOp ρ hρ) = ρ := by
  let P := spectralData ρ hρ
  conv_rhs => rw [spectral_resolution ρ hρ]
  apply ContinuousLinearMap.coe_injective
  refine P.e.toBasis.ext fun j => ?_
  have happ (w : _ → ℝ) :
      spectralSum w P.e (P.e j) = (w j : ℂ) • P.e j := by
    unfold spectralSum
    rw [sum_apply, sum_eq_single j]
    · simp [rankOne_apply, inner_self_eq_norm_sq_to_K, P.e.orthonormal.norm_eq_one]
    · intro k _ hk
      simp [rankOne_apply, P.e.orthonormal.inner_eq_zero hk]
    · simp
  change sqrtOp ρ hρ (sqrtOp ρ hρ (P.e j)) = spectralSum P.p P.e (P.e j)
  unfold sqrtOp
  change spectralSum (fun i => √(P.p i)) P.e
    (spectralSum (fun i => √(P.p i)) P.e (P.e j)) = spectralSum P.p P.e (P.e j)
  rw [happ, map_smul, happ, happ, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (P.nn j)]

theorem gram_vonNeumann {D E₁ E₂ : Type} [Fintype D]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [FiniteDimensional ℂ E₂]
    (A : Register D →L[ℂ] E₁) (C : Register D →L[ℂ] E₂)
    (hgram : (adjoint A).comp A = (adjoint C).comp C)
    (ρ : Register D →L[ℂ] Register D) (hρ : 0 ≤ ρ) :
    vonNeumann (A.comp (ρ.comp (adjoint A))) (sandwich_nonneg A hρ) =
      vonNeumann (C.comp (ρ.comp (adjoint C))) (sandwich_nonneg C hρ) := by
  let R := sqrtOp ρ hρ
  let T₁ := A.comp R
  let T₂ := C.comp R
  have h1 : T₁.comp (adjoint T₁) = A.comp (ρ.comp (adjoint A)) := by
    dsimp only [T₁]
    rw [adjoint_comp, sqrtOp_selfAdjoint, comp_assoc, ← comp_assoc R R, sqrtOp_sq]
  have h2 : T₂.comp (adjoint T₂) = C.comp (ρ.comp (adjoint C)) := by
    dsimp only [T₂]
    rw [adjoint_comp, sqrtOp_selfAdjoint, comp_assoc, ← comp_assoc R R, sqrtOp_sq]
  have h12 : (adjoint T₁).comp T₁ = (adjoint T₂).comp T₂ := by
    apply ContinuousLinearMap.ext
    intro x
    dsimp only [T₁, T₂]
    rw [adjoint_comp, adjoint_comp, sqrtOp_selfAdjoint]
    exact congrArg (fun L : Register D →L[ℂ] Register D => R (L (R x))) hgram
  have e1 := adjoint_mul_vonNeumann T₁
  have e2 := adjoint_mul_vonNeumann T₂
  have hL : vonNeumann (A.comp (ρ.comp (adjoint A))) (sandwich_nonneg A hρ) =
      vonNeumann (T₁.comp (adjoint T₁)) (comp_adjoint_nonneg T₁) := by
    congr 1
    exact h1.symm
  have hR : vonNeumann (C.comp (ρ.comp (adjoint C))) (sandwich_nonneg C hρ) =
      vonNeumann (T₂.comp (adjoint T₂)) (comp_adjoint_nonneg T₂) := by
    congr 1
    exact h2.symm
  have hM : vonNeumann ((adjoint T₁).comp T₁) (adjoint_comp_nonneg T₁) =
      vonNeumann ((adjoint T₂).comp T₂) (adjoint_comp_nonneg T₂) := by
    congr 1
  rw [hL, e1, hM, ← e2, hR]

theorem channel_to_qr {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : Channel X Qubit E) :
    ∃ K : QR X, ∀ x : X,
      (adjoint (M.K x)).comp (M.K x) =
        (adjoint (triangular K.toTri x)).comp (triangular K.toTri x) := by
  let e₀ : Qubit := EuclideanSpace.single 0 1
  let e₁ : Qubit := EuclideanSpace.single 1 1
  let u : X → E := fun x => M.K x e₀
  let v : X → E := fun x => M.K x e₁
  have hsum (w₁ w₂ : Qubit) : ∑ x : X, ⟪M.K x w₁, M.K x w₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ := by
    have hc := congrArg (fun L : Qubit →L[ℂ] Qubit => ⟪L w₁, w₂⟫_ℂ) M.complete
    have h1w : (1 : Qubit →L[ℂ] Qubit) w₁ = w₁ := rfl
    rw [h1w] at hc
    simpa only [sum_apply, sum_inner, comp_apply, adjoint_inner_left] using hc
  have h0 : ∑ x, ‖u x‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (hsum e₀ e₀)
    rw [Complex.re_sum] at h
    have hl : (∑ x : X, (⟪u x, u x⟫_ℂ).re) = ∑ x : X, ‖u x‖ ^ 2 :=
      sum_congr rfl fun x _ => inner_self_eq_norm_sq (𝕜 := ℂ) (u x)
    rw [hl] at h
    simpa [e₀, PiLp.inner_apply, Fin.sum_univ_two] using h
  have h1 : ∑ x, ‖v x‖ ^ 2 = 1 := by
    have h := congrArg Complex.re (hsum e₁ e₁)
    rw [Complex.re_sum] at h
    have hl : (∑ x : X, (⟪v x, v x⟫_ℂ).re) = ∑ x : X, ‖v x‖ ^ 2 :=
      sum_congr rfl fun x _ => inner_self_eq_norm_sq (𝕜 := ℂ) (v x)
    rw [hl] at h
    simpa [e₁, PiLp.inner_apply, Fin.sum_univ_two] using h
  have ho : ∑ x, ⟪v x, u x⟫_ℂ = 0 := by
    simpa [u, v, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two] using hsum e₁ e₀
  obtain ⟨K, hK⟩ := qr_columns u v h0 h1 ho
  refine ⟨K, fun x => ?_⟩
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  simp only [comp_apply, adjoint_inner_left]
  obtain ⟨ha, hb, hc⟩ := hK x
  have hw (w : Qubit) : w = (w 0) • e₀ + (w 1) • e₁ := by
    ext k
    fin_cases k <;> simp [e₀, e₁]
  conv_lhs => rw [hw w₁, hw w₂]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  have huu : ⟪M.K x e₀, M.K x e₀⟫_ℂ = (Complex.normSq (K.A x) : ℂ) := by
    change ⟪u x, u x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ 2).symm.trans (congrArg Complex.ofReal ha.symm)
  have hvv : ⟪M.K x e₁, M.K x e₁⟫_ℂ = (Complex.normSq (K.B x) + Complex.normSq (K.C x) : ℂ) := by
    change ⟪v x, v x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ 2).symm.trans
      ((congrArg Complex.ofReal hb.symm).trans (Complex.ofReal_add _ _))
  have huv : ⟪M.K x e₀, M.K x e₁⟫_ℂ = conj (K.A x) * K.B x := by
    change ⟪u x, v x⟫_ℂ = _
    rw [← conj_inner_symm, ← hc, map_mul, starRingEnd_self_apply]
  have hvu : ⟪M.K x e₁, M.K x e₀⟫_ℂ = K.A x * conj (K.B x) := hc.symm
  rw [huu, hvv, huv, hvu, ← Complex.mul_conj (K.A x), ← Complex.mul_conj (K.B x),
    ← Complex.mul_conj (K.C x), PiLp.inner_apply, Fin.sum_univ_two]
  simp [triangular, RCLike.inner_apply]
  ring

end
end S7
