module

public import S7.PaddedMaps

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section TruePhysicalFactors

structure PhysFactor (r : ℕ) where
  D : Fin r → Type
  fin : ∀ i, Fintype (D i)
  dec : ∀ i, DecidableEq (D i)
  ψ : PartySpace (Fin r) D
  unit : ‖ψ‖ = 1

attribute [instance] PhysFactor.fin PhysFactor.dec

def wPhysFactor {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : PhysFactor r where
  D _ := Bit
  fin _ := inferInstance
  dec _ := inferInstance
  ψ := psi a
  unit := psi_unit ha

def isoPhysFactor {r : ℕ} (φ : PhysFactor r)
    {E : Fin r → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (U : ∀ i : Fin r, Register (φ.D i) →ₗᵢ[ℂ] E i) : PhysFactor r where
  D i := BasisIdx (E i)
  fin _ := inferInstance
  dec _ := inferInstance
  ψ := piTensorOp (fun i => toRegOp (U i).toContinuousLinearMap) φ.ψ
  unit := by
    have hsq : ‖piTensorOp (fun i => toRegOp (U i).toContinuousLinearMap) φ.ψ‖ ^ 2 =
        ‖φ.ψ‖ ^ 2 := by
      have hg : ∀ i : Fin r,
          (adjoint (toRegOp (U i).toContinuousLinearMap)).comp
            (toRegOp (U i).toContinuousLinearMap) =
          (adjoint (1 : Register (φ.D i) →L[ℂ] Register (φ.D i))).comp
            (1 : Register (φ.D i) →L[ℂ] Register (φ.D i)) := by
        intro i
        rw [toRegOp_gram, ContinuousLinearMap.adjoint_one]
        exact linearIsometry_adjoint_comp (U i)
      rw [piOp_norm_sq_eq_of_gram _ (fun _ => 1) hg]
      have hid : piTensorOp (fun i : Fin r => (1 : Register (φ.D i) →L[ℂ] Register (φ.D i)))
          φ.ψ = φ.ψ := by
        ext d
        change (∑ a : ∀ i, φ.D i, φ.ψ a *
          ∏ i, (EuclideanSpace.single (a i) (1 : ℂ) : Register (φ.D i)) (d i)) = φ.ψ d
        have hp (a) : (∏ i, (EuclideanSpace.single (a i) (1 : ℂ) : Register (φ.D i)) (d i)) =
            if a = d then 1 else 0 := by
          by_cases had : a = d
          · subst had; rw [ite_eq_left rfl]; exact prod_eq_one fun _ _ => by simp
          · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp had
            rw [ite_eq_right had]
            exact prod_eq_zero (mem_univ i₀) (by simp [Ne.symm hi₀])
        simp_rw [hp]
        rw [sum_eq_single d]
        · simp
        · intro a _ ha; simp [ha]
        · simp
      rw [hid]
    rw [φ.unit, one_pow] at hsq
    nlinarith [norm_nonneg (piTensorOp (fun i => toRegOp (U i).toContinuousLinearMap) φ.ψ)]

theorem physChannelNonempty {D X E : Type} [Fintype D] [Nonempty D] [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (N : Channel X (Register D) E) : Nonempty (BasisIdx E) := by
  classical
  obtain ⟨d₀⟩ : Nonempty D := inferInstance
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  let e₀ : Register D := EuclideanSpace.single d₀ 1
  have hnorm : ∑ x : X, ‖((toRegIso E).toLinearIsometry.toContinuousLinearMap.comp (N.K x)) e₀‖ ^ 2 =
      ‖e₀‖ ^ 2 := by
    let C : Channel X (Register D) (Register (BasisIdx E)) := {
      K := fun x => toRegOp (N.K x)
      complete := by simp_rw [toRegOp_gram]; exact N.complete }
    exact channel_norm C e₀
  have he0 : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, sum_eq_single d₀]
    · simp [e₀]
    · intro d _ hd; simp [e₀, hd]
    · simp
  have hz (x : X) :
      ‖((toRegIso E).toLinearIsometry.toContinuousLinearMap.comp (N.K x)) e₀‖ ^ 2 = 0 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  simp_rw [hz] at hnorm
  rw [sum_const_zero, he0] at hnorm
  norm_num at hnorm

theorem physFactor_basis_nonempty {r : ℕ} (φ : PhysFactor r) (i : Fin r) :
    Nonempty (φ.D i) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hempty : IsEmpty (∀ k : Fin r, φ.D k) := ⟨fun f => hemp.false (f i)⟩
  have h0 : ‖φ.ψ‖ ^ 2 = 0 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  rw [φ.unit] at h0
  norm_num at h0

def physRaw {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) (y : ∀ i, X i) :
    PartySpace (Fin r) (fun i => BasisIdx (E i)) :=
  piTensorOp (fun i => toRegOp ((M i).K (y i))) φ.ψ

def physProb {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) (y : ∀ i, X i) : ℝ :=
  ‖physRaw φ M y‖ ^ 2

theorem physProb_total {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) :
    ∑ y : ∀ i, X i, physProb φ M y = 1 := by
  let C : ∀ i, Channel (X i) (Register (φ.D i)) (Register (BasisIdx (E i))) :=
    fun i => {
      K := fun x => toRegOp ((M i).K x)
      complete := by simp_rw [toRegOp_gram]; exact (M i).complete }
  have hn := channel_norm (piTensorChannel C) φ.ψ
  rw [φ.unit, one_pow] at hn
  exact hn

def physDefaultKet {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) :
    PartySpace (Fin r) (fun i => BasisIdx (E i)) :=
  EuclideanSpace.single
    (fun i =>
      have : Nonempty (φ.D i) := physFactor_basis_nonempty φ i
      ⟨0, Fin.pos_iff_nonempty.mpr (physChannelNonempty (M i))⟩) 1

theorem physDefaultKet_unit {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) :
    ‖physDefaultKet φ M‖ = 1 := by
  have hsq : ‖physDefaultKet φ M‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let d₀ : ∀ i, BasisIdx (E i) :=
      fun i =>
        have : Nonempty (φ.D i) := physFactor_basis_nonempty φ i
        ⟨0, Fin.pos_iff_nonempty.mpr (physChannelNonempty (M i))⟩
    rw [sum_eq_single d₀]
    · simp [physDefaultKet, d₀]
    · intro d _ hd; simp [physDefaultKet, d₀, hd]
    · simp
  nlinarith [norm_nonneg (physDefaultKet φ M)]

def physPost {r : ℕ} (φ : PhysFactor r)
    {X E : Fin r → Type} [∀ i, Fintype (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i)) (y : ∀ i, X i) : PhysFactor r where
  D i := BasisIdx (E i)
  fin _ := inferInstance
  dec _ := inferInstance
  ψ :=
    if physProb φ M y = 0 then physDefaultKet φ M
    else (Complex.ofReal ((√(physProb φ M y))⁻¹)) • physRaw φ M y
  unit := by
    by_cases h : physProb φ M y = 0
    · rw [ite_eq_left h]
      exact physDefaultKet_unit φ M
    · rw [ite_eq_right h, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
      have hnr : √(physProb φ M y) = ‖physRaw φ M y‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hnr, inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 => by simp [physProb, h0] at h)]

def physStage {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (φ : F → PhysFactor r)
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i)) :
    StageOut (Fin r) (fun i => ∀ f : F, X f i)
      (fun j => PartySpace F (fun f => BasisIdx (E f j))) where
  P x := ∏ f : F, physProb (φ f) (M f) (fun i => x i f)
  nn x := prod_nonneg fun f _ => sq_nonneg _
  total := by
    rw [← (piFlipEquiv (D := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i => ∏ f : F, physProb (φ f) (M f) (fun i => x i f))]
    change (∑ y : ∀ f, ∀ i, X f i, ∏ f : F, physProb (φ f) (M f) (y f)) = 1
    rw [← Fintype.prod_sum (fun f yf => physProb (φ f) (M f) yf)]
    exact prod_eq_one fun f _ => physProb_total (φ f) (M f)
  B j x := piReduceTo j (piCollectKet (fun f => (physPost (φ f) (M f) (fun i => x i f)).ψ))
  pos j _ := piReduce_pos j _
  trace1 j x := piReduce_trace1 j (piCollect_unit _ fun f => (physPost (φ f) (M f) _).unit)

def WRepresentable {r : ℕ} (φ : PhysFactor r) (s : PhaseState (Fin r)) : Prop :=
  ∃ W : ∀ i : Fin r, Qubit →L[ℂ] Register (φ.D i),
    φ.ψ = piTensorOp W (phaseKet s) ∧
    ∀ i : Fin r, ∀ v : Qubit, ‖W i v‖ ^ 2 ≤ ‖v‖ ^ 2

theorem wPhysFactor_representable {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) :
    WRepresentable (wPhysFactor ha) (startState ha) :=
  ⟨fun _ => (1 : Qubit →L[ℂ] Qubit), (piOp_id_qubits (psi a)).symm, fun _ _ => le_rfl⟩

theorem isoPhysFactor_representable {r : ℕ} {φ : PhysFactor r} {s : PhaseState (Fin r)}
    (hrep : WRepresentable φ s)
    {E : Fin r → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (U : ∀ i : Fin r, Register (φ.D i) →ₗᵢ[ℂ] E i) :
    WRepresentable (isoPhysFactor φ U) s := by
  obtain ⟨W, hψ, hW⟩ := hrep
  refine ⟨fun i => (toRegOp (U i).toContinuousLinearMap).comp (W i), ?_, fun i v => ?_⟩
  · change piTensorOp (fun i => toRegOp (U i).toContinuousLinearMap) φ.ψ = _
    rw [hψ]
    exact congrArg (fun T => T (phaseKet s))
      (piTensorOp_comp (fun i => toRegOp (U i).toContinuousLinearMap) W)
  · change ‖toRegIso (E i) (U i (W i v))‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    exact hW i v

def liftInl {D : Type} [Fintype D] :
    Register D →ₗᵢ[ℂ] Register (D ⊕ Bit) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun d => v d) (fun _ => 0))
  map_add' x y := by ext (d | b) <;> simp
  map_smul' c x := by ext (d | b) <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp

def liftInr {D : Type} [Fintype D] :
    Qubit →ₗᵢ[ℂ] Register (D ⊕ Bit) where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun b => v b))
  map_add' x y := by ext (d | b) <;> simp
  map_smul' c x := by ext (d | b) <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp

def liftPureChannel {D X E : Type} [Fintype D] [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (W : Qubit →L[ℂ] Register D) (hW : ∀ v : Qubit, ‖W v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (N : Channel X (Register D) E) :
    Channel (Option X) Qubit (Register (BasisIdx E ⊕ Bit)) where
  K
    | some x => liftInl.toContinuousLinearMap.comp ((toRegOp (N.K x)).comp W)
    | none => liftInr.toContinuousLinearMap.comp (defectSqrt W hW)
  complete := by
    apply complete_of_norms
    intro v
    rw [Fintype.sum_option]
    dsimp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [LinearIsometry.norm_map]
    simp_rw [LinearIsometry.norm_map]
    have hN : (∑ x : X, ‖toRegOp (N.K x) (W v)‖ ^ 2) = ‖W v‖ ^ 2 := by
      let C : Channel X (Register D) (Register (BasisIdx E)) := {
        K := fun x => toRegOp (N.K x)
        complete := by simp_rw [toRegOp_gram]; exact N.complete }
      exact channel_norm C (W v)
    rw [hN]
    have hc := congrArg (fun T : Qubit →L[ℂ] Qubit => RCLike.re ⟪T v, v⟫_ℂ)
      (defectSqrt_complete W hW)
    rw [add_apply, inner_add_left, map_add, one_apply_eq_self,
      comp_apply, adjoint_inner_left, comp_apply, adjoint_inner_left,
      ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ),
      ← norm_sq_eq_re_inner (𝕜 := ℂ), add_comm] at hc
    exact hc

theorem liftPure_none_raw_zero {r : ℕ} {D X E : Fin r → Type}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (W : ∀ i, Qubit →L[ℂ] Register (D i))
    (hW : ∀ i v, ‖W i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (M : ∀ i, Channel (X i) (Register (D i)) (E i))
    (s : PhaseState (Fin r))
    (hunit : ‖piTensorOp W (phaseKet s)‖ = 1)
    (z : ∀ i, Option (X i)) {i₀ : Fin r} (hi₀ : z i₀ = none) :
    pureFactorRaw (fun i => liftPureChannel (W i) (hW i) (M i)) s z = 0 := by
  have hann := contraction_defect_annihilates W hW s hunit i₀
  unfold pureFactorRaw
  let R₀ : Fin r → Qubit →L[ℂ] Qubit :=
    Function.update (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) i₀ (defectSqrt (W i₀) (hW i₀))
  have hR0_ket : piTensorOp R₀ (phaseKet s) = 0 := by
    rw [← atSite_piTensorOp i₀ (defectSqrt (W i₀) (hW i₀)) (fun _ => 1) rfl (phaseKet s),
      piOp_id_qubits, hann]
  let L_after : ∀ i : Fin r,
      Qubit →L[ℂ] Register (BasisIdx (Register (BasisIdx (E i) ⊕ Bit))) :=
    fun i =>
      if i = i₀ then toRegOp liftInr.toContinuousLinearMap
      else toRegOp ((liftPureChannel (W i) (hW i) (M i)).K (z i))
  have hcomp : (fun i => toRegOp ((liftPureChannel (W i) (hW i) (M i)).K (z i))) =
      (fun i => (L_after i).comp (R₀ i)) := by
    funext i
    by_cases h : i = i₀
    · subst h
      simp only [L_after, ↓reduceIte, R₀, Function.update_self, hi₀, liftPureChannel]
      rfl
    · simp only [L_after, h, ↓reduceIte, R₀, Function.update_of_ne h]
      rfl
  rw [hcomp]
  have hc := congrArg (fun T => T (phaseKet s)) (piTensorOp_comp L_after R₀)
  dsimp only [comp_apply] at hc
  rw [← hc, hR0_ket, map_zero]

theorem liftPure_some_prob {r : ℕ} (φ : PhysFactor r) {s : PhaseState (Fin r)}
    (W : ∀ i, Qubit →L[ℂ] Register (φ.D i))
    (hψ : φ.ψ = piTensorOp W (phaseKet s))
    (hW : ∀ i v, ‖W i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {X E : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i))
    (y : ∀ i, X i) :
    pureFactorProb (fun i => liftPureChannel (W i) (hW i) (M i)) s (fun i => some (y i)) =
      physProb φ M y := by
  unfold pureFactorProb pureFactorRaw physProb physRaw
  rw [hψ]
  have hc := congrArg (fun T => T (phaseKet s))
    (piTensorOp_comp (fun i => toRegOp ((M i).K (y i))) W)
  dsimp only [comp_apply] at hc
  rw [hc]
  refine piOp_norm_sq_eq_of_gram _ _ (fun i => ?_) (phaseKet s)
  rw [toRegOp_gram]
  dsimp only [liftPureChannel]
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  simp only [comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inner_map_map]

theorem physPost_representable {r : ℕ} (φ : PhysFactor r) {s : PhaseState (Fin r)}
    (W : ∀ i, Qubit →L[ℂ] Register (φ.D i))
    (hψ : φ.ψ = piTensorOp W (phaseKet s))
    (hW : ∀ i v, ‖W i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {X E : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i))
    (K : ∀ i, QR (Option (X i)))
    (hgram : ∀ i z,
      (adjoint ((liftPureChannel (W i) (hW i) (M i)).K z)).comp
        ((liftPureChannel (W i) (hW i) (M i)).K z) =
      (adjoint (triangular (K i).toTri z)).comp (triangular (K i).toTri z))
    (y : ∀ i, X i) (hpos : 0 < physProb φ M y) :
    WRepresentable (physPost φ M y) (stageState K s (fun i => some (y i))) := by
  have hg_some (i : Fin r) :
      (adjoint ((toRegOp ((M i).K (y i))).comp (W i))).comp
        ((toRegOp ((M i).K (y i))).comp (W i)) =
      (adjoint (triangular (K i).toTri (some (y i)))).comp
        (triangular (K i).toTri (some (y i))) := by
    rw [← hgram i (some (y i))]
    dsimp only [liftPureChannel]
    apply ContinuousLinearMap.ext
    intro w₁
    apply ext_inner_right ℂ
    intro w₂
    simp only [comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.inner_map_map]
  choose W' hW'_eq hW'_contr using fun i =>
    gram_contraction_factor ((toRegOp ((M i).K (y i))).comp (W i))
      (triangular (K i).toTri (some (y i))) (hg_some i)
  refine ⟨W', ?_, hW'_contr⟩
  have hp_stage : stageProb K s (fun i => some (y i)) = physProb φ M y := by
    rw [← pureFactorProb_eq (fun i => liftPureChannel (W i) (hW i) (M i)) s K hgram,
      liftPure_some_prob φ W hψ hW M y]
  change (if physProb φ M y = 0 then physDefaultKet φ M
    else (Complex.ofReal ((√(physProb φ M y))⁻¹)) • physRaw φ M y) =
    piTensorOp W' (phaseKet (stageState K s (fun i => some (y i))))
  rw [ite_eq_right hpos.ne']
  unfold physRaw
  rw [hψ]
  have hc1 := congrArg (fun T => T (phaseKet s))
    (piTensorOp_comp (fun i => toRegOp ((M i).K (y i))) W)
  dsimp only [comp_apply] at hc1
  rw [hc1]
  have hfn : (fun i => (toRegOp ((M i).K (y i))).comp (W i)) =
      (fun i => (W' i).comp (triangular (K i).toTri (some (y i)))) :=
    funext fun i => (hW'_eq i).symm
  rw [hfn]
  have hc2 := congrArg (fun T => T (phaseKet s))
    (piTensorOp_comp W' (fun i => triangular (K i).toTri (some (y i))))
  dsimp only [comp_apply] at hc2
  rw [← hc2, stageOp_ket, map_smul, hp_stage, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_smul]

end TruePhysicalFactors

end
end S7
