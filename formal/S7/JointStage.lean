module

public import S7.FactorStage
public import S7.PureInstrument
public import S7.Arrays

/-! Product pure-instrument stages across finitely many independent
W-family factors, establishing tensor-product additivity of the
classical-quantum entropies and connecting the all-subset Salek-Winter
constraints directly to Flow. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexOrder
noncomputable section

def optionInsertEquiv {F : Type} [DecidableEq F] {a : F} {S : Finset F} (ha : a ∉ S) :
    Option S ≃ (insert a S : Finset F) where
  toFun
    | none => ⟨a, mem_insert_self a S⟩
    | some f => ⟨f.1, mem_insert_of_mem f.2⟩
  invFun x :=
    if h : x.1 = a then none else some ⟨x.1, (mem_insert.mp x.2).resolve_left h⟩
  left_inv
    | none => by simp
    | some f => by
      have hne : f.1 ≠ a := fun h => ha (h ▸ f.2)
      simp [hne]
  right_inv x := by
    by_cases h : x.1 = a
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp [h]

def piInsertEquiv {F : Type} [DecidableEq F] (Y : F → Type) {a : F} {S : Finset F}
    (ha : a ∉ S) : (Y a × (∀ f : S, Y f.1)) ≃ (∀ f : (insert a S : Finset F), Y f.1) where
  toFun p x :=
    if h : x.1 = a then cast (congrArg Y h.symm) p.1
    else p.2 ⟨x.1, (mem_insert.mp x.2).resolve_left h⟩
  invFun y := (y ⟨a, mem_insert_self a S⟩, fun f => y ⟨f.1, mem_insert_of_mem f.2⟩)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun f => ?_)
    have hne : f.1 ≠ a := fun h => ha (h ▸ f.2)
    simp [hne]
  right_inv y := by
    funext ⟨x, hx⟩
    by_cases h : x = a
    · subst x; simp
    · simp [h]

theorem shannon_sub_prod {F : Type} [DecidableEq F] {Y : F → Type} [∀ f, Fintype (Y f)]
    (q : ∀ f : F, Y f → ℝ) (ht : ∀ f, ∑ u : Y f, q f u = 1) (S : Finset F) :
    shannon (fun y : ∀ f : S, Y f.1 => ∏ f : S, q f.1 (y f)) =
      ∑ f ∈ S, shannon (q f) := by
  induction S using Finset.induction_on with
  | empty =>
    let y₀ : ∀ f : (∅ : Finset F), Y f.1 := fun f => (notMem_empty f.1 f.2).elim
    have huniq (y : ∀ f : (∅ : Finset F), Y f.1) : y = y₀ :=
      funext fun f => (notMem_empty f.1 f.2).elim
    unfold shannon
    rw [sum_empty, sum_eq_single y₀ (fun y _ hy => (hy (huniq y)).elim)
      (fun h => (h (mem_univ _)).elim)]
    simp
  | insert a S ha ih =>
    have hprod (u : Y a) (v : ∀ f : S, Y f.1) :
        (∏ x : (insert a S : Finset F), q x.1 (piInsertEquiv Y ha (u, v) x)) =
          q a u * ∏ f : S, q f.1 (v f) := by
      rw [← (optionInsertEquiv ha).prod_comp]
      rw [Fintype.prod_option]
      congr 1
      · simp [optionInsertEquiv, piInsertEquiv]
      · refine prod_congr rfl fun f _ => ?_
        have hne : f.1 ≠ a := fun h => ha (h ▸ f.2)
        simp [optionInsertEquiv, piInsertEquiv, hne]
    have hv_sum : (∑ v : ∀ f : S, Y f.1, ∏ f : S, q f.1 (v f)) = 1 := by
      rw [← Fintype.prod_sum]
      exact prod_eq_one fun f _ => ht f.1
    unfold shannon at ih ⊢
    rw [← (piInsertEquiv Y ha).sum_comp, Fintype.sum_prod_type]
    simp_rw [hprod, negMulLog_mul]
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum, ht a, hv_sum, one_mul]
    rw [ih, sum_insert ha]

theorem shannon_prod {F : Type} [Fintype F] [DecidableEq F] {Y : F → Type} [∀ f, Fintype (Y f)]
    (q : ∀ f : F, Y f → ℝ) (ht : ∀ f, ∑ u : Y f, q f u = 1) :
    shannon (fun y : ∀ f : F, Y f => ∏ f : F, q f (y f)) =
      ∑ f : F, shannon (q f) := by
  classical
  let e : (∀ f : F, Y f) ≃ (∀ f : (univ : Finset F), Y f.1) := {
    toFun := fun y f => y f.1
    invFun := fun y f => y ⟨f, mem_univ f⟩
    left_inv := fun _ => rfl
    right_inv := fun y => by funext ⟨f, _⟩; rfl }
  have hp (y : ∀ f : F, Y f) :
      (∏ f : F, q f (y f)) = ∏ f : (univ : Finset F), q f.1 (e y f) := by
    let eu : F ≃ (univ : Finset F) :=
      ⟨fun f => ⟨f, mem_univ f⟩, fun f => f.1, fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [← eu.prod_comp]
    rfl
  unfold shannon
  simp_rw [hp]
  change (∑ y : ∀ f : F, Y f,
      negMulLog (∏ f : (univ : Finset F), q f.1 (e y f))) = _
  rw [e.sum_comp (fun z : ∀ f : (univ : Finset F), Y f.1 =>
    negMulLog (∏ f : (univ : Finset F), q f.1 (z f)))]
  exact shannon_sub_prod q ht univ

def optionEraseEquiv {F : Type} [DecidableEq F] (f₀ : F) :
    Option {f : F // f ≠ f₀} ≃ F where
  toFun
    | none => f₀
    | some f => f.1
  invFun f := if h : f = f₀ then none else some ⟨f, h⟩
  left_inv
    | none => by simp
    | some f => by simp [f.2]
  right_inv f := by
    by_cases h : f = f₀
    · subst f; simp
    · simp [h]

def splitFactorEquiv {F : Type} [DecidableEq F] (Y : F → Type) (f₀ : F) :
    (Y f₀ × (∀ f : {f : F // f ≠ f₀}, Y f.1)) ≃ (∀ f : F, Y f) where
  toFun p f := if h : f = f₀ then cast (congrArg Y h.symm) p.1 else p.2 ⟨f, h⟩
  invFun y := (y f₀, fun f => y f.1)
  left_inv p := by
    refine Prod.ext (by simp) (funext fun f => ?_)
    simp [f.2]
  right_inv y := by
    funext f
    by_cases h : f = f₀
    · subst f; simp
    · simp [h]

theorem sum_prod_single {F : Type} [Fintype F] [DecidableEq F]
    {Y : F → Type} [∀ f, Fintype (Y f)]
    (q : ∀ f : F, Y f → ℝ) (ht : ∀ f, ∑ u : Y f, q f u = 1)
    (g : ∀ f : F, Y f → ℝ) :
    (∑ y : ∀ f : F, Y f, (∏ f : F, q f (y f)) * (∑ f₀ : F, g f₀ (y f₀))) =
      ∑ f₀ : F, ∑ u : Y f₀, q f₀ u * g f₀ u := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f₀ _ => ?_
  rw [← (splitFactorEquiv Y f₀).sum_comp, Fintype.sum_prod_type]
  have hprod (u : Y f₀) (rest : ∀ f : {f : F // f ≠ f₀}, Y f.1) :
      (∏ f : F, q f (splitFactorEquiv Y f₀ (u, rest) f)) =
        q f₀ u * ∏ f : {f : F // f ≠ f₀}, q f.1 (rest f) := by
    rw [← (optionEraseEquiv f₀).prod_comp, Fintype.prod_option]
    congr 1
    · simp [optionEraseEquiv, splitFactorEquiv]
    · refine prod_congr rfl fun f _ => ?_
      simp [optionEraseEquiv, splitFactorEquiv, f.2]
  have hval (u : Y f₀) (rest : ∀ f : {f : F // f ≠ f₀}, Y f.1) :
      splitFactorEquiv Y f₀ (u, rest) f₀ = u := by
    simp [splitFactorEquiv]
  have hrest : (∑ rest : ∀ f : {f : F // f ≠ f₀}, Y f.1,
      ∏ f : {f : F // f ≠ f₀}, q f.1 (rest f)) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun f _ => ht f.1
  refine sum_congr rfl fun u _ => ?_
  simp_rw [hprod, hval, mul_right_comm (q f₀ u) _ (g f₀ u)]
  rw [← mul_sum, hrest, mul_one]

theorem qubit_finrank_card :
    Fintype.card (Fin (Module.finrank ℂ Qubit)) = Fintype.card Bit := by
  rw [Fintype.card_fin, finrank_euclideanSpace]

def tensorEigen {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f) :
    EigenData (Qubits F) (F → Fin (Module.finrank ℂ Qubit)) where
  e := tensorBasis (fun f => (spectralData (A f) (hA f)).e) qubit_finrank_card
  p z := ∏ f : F, (spectralData (A f) (hA f)).p (z f)
  nn z := prod_nonneg fun f _ => (spectralData (A f) (hA f)).nn (z f)

def tensorDensity {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f) :
    Qubits F →L[ℂ] Qubits F :=
  spectralSum (tensorEigen A hA).p (tensorEigen A hA).e

theorem tensorDensity_pos {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f) :
    0 ≤ tensorDensity A hA := by
  unfold tensorDensity spectralSum
  refine sum_nonneg fun z _ => smul_op_nonneg ((tensorEigen A hA).nn z) ?_
  exact (isStarProjection_rankOne_self (𝕜 := ℂ)
    ((tensorEigen A hA).e.orthonormal.norm_eq_one z)).nonneg

theorem tensorDensity_obs {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f) :
    obs (spectralData (tensorDensity A hA) (tensorDensity_pos A hA)) =
      obs (tensorEigen A hA) := by
  rw [spectral_obs]
  funext T
  let E := tensorEigen A hA
  have heig (z) : tensorDensity A hA (E.e z) = (E.p z : ℂ) • E.e z := by
    unfold tensorDensity spectralSum
    rw [sum_apply, sum_eq_single z]
    · simp [E, rankOne_apply, inner_self_eq_norm_sq_to_K, E.e.orthonormal.norm_eq_one]
    · intro w _ hw
      simp [E, rankOne_apply, E.e.orthonormal.inner_eq_zero hw]
    · simp
  exact trace_diagonal (tensorDensity A hA) E.e E.p heig T

theorem tensorDensity_inner {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f) (y z : F → Qubit) :
    ⟪tensorKet y, tensorDensity A hA (tensorKet z)⟫_ℂ =
      ∏ f : F, ⟪y f, A f (z f)⟫_ℂ := by
  unfold tensorDensity tensorEigen
  have hbe : ⇑(tensorBasis (fun f => (spectralData (A f) (hA f)).e) qubit_finrank_card) =
      fun w => tensorKet (fun f => (spectralData (A f) (hA f)).e (w f)) :=
    funext (tensor_basis_apply _ qubit_finrank_card)
  dsimp only
  rw [hbe, tensor_form]
  refine prod_congr rfl fun f _ => ?_
  rw [← spectral_resolution (A f) (hA f)]

theorem tensorDensity_trace1 {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f)
    (hn : ∀ f, trState (A f) 1 = 1) :
    trState (tensorDensity A hA) 1 = 1 := by
  rw [← spectral_obs (tensorDensity A hA) (tensorDensity_pos A hA),
    tensorDensity_obs, obs_one]
  unfold tensorEigen
  dsimp only
  rw [← Fintype.prod_sum]
  refine prod_eq_one fun f _ => ?_
  rw [← obs_one, spectral_obs]
  exact hn f

theorem tensorDensity_vonNeumann {F : Type} [Fintype F] [DecidableEq F]
    (A : F → Qubit →L[ℂ] Qubit) (hA : ∀ f, 0 ≤ A f)
    (hn : ∀ f, trState (A f) 1 = 1) :
    vonNeumann (tensorDensity A hA) (tensorDensity_pos A hA) =
      ∑ f : F, vonNeumann (A f) (hA f) := by
  unfold vonNeumann
  rw [same_obs_entropy _ (tensorEigen A hA) (tensorDensity_obs A hA)]
  change shannon (fun z : F → Fin (Module.finrank ℂ Qubit) =>
    ∏ f : F, (spectralData (A f) (hA f)).p (z f)) =
    ∑ f : F, shannon (spectralData (A f) (hA f)).p
  refine shannon_prod _ fun f => ?_
  rw [← obs_one, spectral_obs]
  exact hn f

theorem collect_reduce_eq {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (j : Fin r) (ψ : F → Qubits (Fin r)) :
    reduceTo j (collectKet ψ) =
      tensorDensity (fun f => reduceTo j (ψ f)) (fun f => reduce_pos j (ψ f)) := by
  let V := tensorBasis (fun _ : F => stdOrthonormalBasis ℂ Qubit) (by
    rw [Fintype.card_fin, finrank_euclideanSpace])
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun w₁ => ext_inner_left_basis V.toBasis fun w₂ => ?_
  change ⟪V w₂, reduceTo j (collectKet ψ) (V w₁)⟫_ℂ =
    ⟪V w₂, tensorDensity (fun f => reduceTo j (ψ f)) (fun f => reduce_pos j (ψ f)) (V w₁)⟫_ℂ
  simp only [V, tensor_basis_apply, collected_form, tensorDensity_inner]

theorem tensorDensity_prod_sum {F : Type} [Fintype F] [DecidableEq F]
    {Z : F → Type} [∀ f, Fintype (Z f)]
    (w : ∀ f : F, Z f → ℝ) (W : F → ℝ)
    (A : ∀ f : F, Z f → Qubit →L[ℂ] Qubit) (hA : ∀ f z, 0 ≤ A f z)
    (C : F → Qubit →L[ℂ] Qubit) (hC : ∀ f, 0 ≤ C f)
    (heq : ∀ f : F, (∑ z : Z f, (w f z : ℂ) • A f z) = (W f : ℂ) • C f) :
    (∑ z : ∀ f : F, Z f,
      ((∏ f : F, w f (z f)) : ℂ) •
        tensorDensity (fun f => A f (z f)) (fun f => hA f (z f))) =
    ((∏ f : F, W f) : ℂ) • tensorDensity C hC := by
  let V := tensorBasis (fun _ : F => stdOrthonormalBasis ℂ Qubit) (by
    rw [Fintype.card_fin, finrank_euclideanSpace])
  apply ContinuousLinearMap.coe_injective
  refine V.toBasis.ext fun w₁ => ext_inner_left_basis V.toBasis fun w₂ => ?_
  change ⟪V w₂, (∑ z : ∀ f : F, Z f,
      ((∏ f : F, w f (z f)) : ℂ) •
        tensorDensity (fun f => A f (z f)) (fun f => hA f (z f))) (V w₁)⟫_ℂ =
    ⟪V w₂, (((∏ f : F, W f) : ℂ) • tensorDensity C hC) (V w₁)⟫_ℂ
  rw [sum_apply, inner_sum, smul_apply, inner_smul_right]
  simp only [V, tensor_basis_apply, smul_apply, inner_smul_right,
    tensorDensity_inner, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun f z => (w f z : ℂ) *
    ⟪stdOrthonormalBasis ℂ Qubit (w₂ f), A f z (stdOrthonormalBasis ℂ Qubit (w₁ f))⟫_ℂ)]
  refine prod_congr rfl fun f _ => ?_
  have hf := congrArg (fun L : Qubit →L[ℂ] Qubit =>
    ⟪stdOrthonormalBasis ℂ Qubit (w₂ f), L (stdOrthonormalBasis ℂ Qubit (w₁ f))⟫_ℂ) (heq f)
  simpa only [sum_apply, inner_sum, smul_apply, inner_smul_right] using hf

section MultiFactor
variable {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
  {X : F → Fin r → Type} [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
  (K : ∀ f i, QR (X f i)) (s : F → PhaseState (Fin r))

def flipTupleEquiv : (∀ i : Fin r, ∀ f : F, X f i) ≃ (∀ f : F, ∀ i : Fin r, X f i) where
  toFun x f i := x i f
  invFun y i f := y f i
  left_inv _ := rfl
  right_inv _ := rfl

def jointQRStage : StageOut (Fin r) (fun i => ∀ f : F, X f i) (fun _ => Qubits F) where
  P x := ∏ f : F, stageProb (K f) (s f) (fun i => x i f)
  nn x := prod_nonneg fun f _ => stageProb_nn (K f) (s f) _
  total := by
    rw [← (flipTupleEquiv (X := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i => ∏ f : F, stageProb (K f) (s f) (fun i => x i f))]
    change (∑ y : ∀ f : F, ∀ i : Fin r, X f i,
      ∏ f : F, stageProb (K f) (s f) (y f)) = 1
    rw [← Fintype.prod_sum (fun f y => stageProb (K f) (s f) y)]
    exact prod_eq_one fun f _ => stageProb_total (K f) (s f)
  B j x := reduceTo j (collectKet (fun f => phaseKet (stageState (K f) (s f) (fun i => x i f))))
  pos j x := reduce_pos j _
  trace1 j x := by
    rw [collect_reduce_eq]
    refine tensorDensity_trace1 _ _ fun f => ?_
    let t := stageState (K f) (s f) (fun i => x i f)
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos j (phaseKet t))]
    exact marginal_one t j

theorem jointQR_shannon :
    shannon (jointQRStage K s).P = ∑ f : F, factorStepH (K f) (s f) r := by
  unfold shannon
  rw [← (flipTupleEquiv (X := X)).symm.sum_comp
    (fun x : ∀ i, ∀ f, X f i => negMulLog ((jointQRStage K s).P x))]
  change shannon (fun y : ∀ f : F, ∀ i : Fin r, X f i =>
    ∏ f : F, stageProb (K f) (s f) (y f)) = _
  rw [shannon_prod _ (fun f => stageProb_total (K f) (s f))]
  refine sum_congr rfl fun f _ => ?_
  unfold factorStepH shannon stageProb
  exact (fullEquiv (X f)).symm.sum_comp (fun z => negMulLog (histProb (K f) (s f) r z))

theorem jointQR_condS (j : Fin r) :
    (∑ x, (jointQRStage K s).P x *
      vonNeumann ((jointQRStage K s).B j x) ((jointQRStage K s).pos j x)) =
    ∑ f : F, stageColl (K f) (s f) (ent univ j) := by
  have htr1 (t : PhaseState (Fin r)) : trState (reduceTo j (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t j
  have hvn (x : ∀ i : Fin r, ∀ f : F, X f i) :
      vonNeumann ((jointQRStage K s).B j x) ((jointQRStage K s).pos j x) =
        ∑ f : F, partyS univ (stageState (K f) (s f) (fun i => x i f)).a j := by
    have heq : (jointQRStage K s).B j x =
        tensorDensity (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (fun i => x i f))))
          (fun f => reduce_pos j _) :=
      collect_reduce_eq j _
    have hc : vonNeumann ((jointQRStage K s).B j x) ((jointQRStage K s).pos j x) =
        vonNeumann (tensorDensity
          (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (fun i => x i f))))
          (fun f => reduce_pos j _)) (tensorDensity_pos _ _) := by
      congr 1
    rw [hc, tensorDensity_vonNeumann _ _ (fun f => htr1 _)]
    exact sum_congr rfl fun f _ => marginal_S (stageState (K f) (s f) (fun i => x i f)) j
  simp_rw [hvn]
  rw [← (flipTupleEquiv (X := X)).symm.sum_comp
    (fun x : ∀ i, ∀ f, X f i =>
      (jointQRStage K s).P x *
        ∑ f : F, partyS univ (stageState (K f) (s f) (fun i => x i f)).a j)]
  change (∑ y : ∀ f : F, ∀ i : Fin r, X f i,
      (∏ f : F, stageProb (K f) (s f) (y f)) *
        (∑ f : F, partyS univ (stageState (K f) (s f) (y f)).a j)) = _
  rw [sum_prod_single (fun f => stageProb (K f) (s f))
    (fun f => stageProb_total (K f) (s f))
    (fun f yf => partyS univ (stageState (K f) (s f) yf).a j)]
  rfl

theorem jointQR_singleProb (j : Fin r) (u : ∀ f : F, X f j) :
    singleProb (jointQRStage K s) j u =
      ∏ f : F, outProb (K f j) j (s f) (u f) := by
  unfold singleProb
  rw [sum_filter,
    ← (flipTupleEquiv (X := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i => if x j = u then (jointQRStage K s).P x else 0)]
  have hiff (y : ∀ f : F, ∀ i : Fin r, X f i) :
      ((flipTupleEquiv (X := X)).symm y j = u) ↔ ∀ f : F, y f j = u f :=
    funext_iff
  have hterm (y : ∀ f : F, ∀ i : Fin r, X f i) :
      (if (flipTupleEquiv (X := X)).symm y j = u then
        (jointQRStage K s).P ((flipTupleEquiv (X := X)).symm y) else 0) =
      ∏ f : F, (if y f j = u f then stageProb (K f) (s f) (y f) else 0) := by
    by_cases h : (flipTupleEquiv (X := X)).symm y j = u
    · have hall := (hiff y).mp h
      rw [ite_eq_left h]
      refine prod_congr rfl fun f _ => ?_
      rw [ite_eq_left (hall f)]
      rfl
    · rw [ite_eq_right h]
      have hnot : ¬ ∀ f : F, y f j = u f := fun hall => h ((hiff y).mpr hall)
      push Not at hnot
      obtain ⟨f₀, hf₀⟩ := hnot
      symm
      exact prod_eq_zero (mem_univ f₀) (ite_eq_right hf₀)
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun f (yf : ∀ i : Fin r, X f i) => if yf j = u f then stageProb (K f) (s f) yf else 0)]
  refine prod_congr rfl fun f _ => ?_
  rw [← sum_filter]
  exact stage_single_prob (K f) (s f) j (u f)

theorem jointQR_singleOp (j : Fin r) (u : ∀ f : F, X f j)
    (hpos : 0 < singleProb (jointQRStage K s) j u) :
    singleOp (jointQRStage K s) j u =
      tensorDensity (fun f => reduceTo j (phaseKet (advance (K f j) j (s f) (u f))))
        (fun _ => reduce_pos j _) := by
  unfold singleOp
  rw [sum_filter,
    ← (flipTupleEquiv (X := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i =>
        if x j = u then
          ((jointQRStage K s).P x : ℂ) • (jointQRStage K s).B j x
        else 0)]
  have hiff (y : ∀ f : F, ∀ i : Fin r, X f i) :
      ((flipTupleEquiv (X := X)).symm y j = u) ↔ ∀ f : F, y f j = u f :=
    funext_iff
  let w : ∀ f : F, (∀ i : Fin r, X f i) → ℝ :=
    fun f yf => if yf j = u f then stageProb (K f) (s f) yf else 0
  have hterm (y : ∀ f : F, ∀ i : Fin r, X f i) :
      (if (flipTupleEquiv (X := X)).symm y j = u then
        ((jointQRStage K s).P ((flipTupleEquiv (X := X)).symm y) : ℂ) •
          (jointQRStage K s).B j ((flipTupleEquiv (X := X)).symm y)
      else 0) =
      (Complex.ofReal (∏ f : F, w f (y f))) •
        tensorDensity (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (y f))))
          (fun f => reduce_pos j _) := by
    have hB : (jointQRStage K s).B j ((flipTupleEquiv (X := X)).symm y) =
        tensorDensity (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (y f))))
          (fun f => reduce_pos j _) :=
      collect_reduce_eq j _
    by_cases h : (flipTupleEquiv (X := X)).symm y j = u
    · have hall := (hiff y).mp h
      have hpw : (jointQRStage K s).P ((flipTupleEquiv (X := X)).symm y) =
          ∏ f : F, w f (y f) := by
        refine prod_congr rfl fun f _ => ?_
        dsimp only [w]
        rw [ite_eq_left (hall f)]
        rfl
      rw [ite_eq_left h, hB, hpw]
    · rw [ite_eq_right h]
      have hnot : ¬ ∀ f : F, y f j = u f := fun hall => h ((hiff y).mpr hall)
      push Not at hnot
      obtain ⟨f₀, hf₀⟩ := hnot
      have hp0 : (∏ f : F, w f (y f)) = 0 :=
        prod_eq_zero (mem_univ f₀) (ite_eq_right hf₀)
      rw [hp0]
      exact (zero_smul ℂ _).symm
  simp_rw [hterm]
  have hfac (f : F) :
      (∑ yf : ∀ i : Fin r, X f i,
        (w f yf : ℂ) • reduceTo j (phaseKet (stageState (K f) (s f) yf))) =
      (outProb (K f j) j (s f) (u f) : ℂ) •
        reduceTo j (phaseKet (advance (K f j) j (s f) (u f))) := by
    rw [← stage_single_op (K f) (s f) j (u f), sum_filter]
    refine sum_congr rfl fun yf _ => ?_
    dsimp only [w]
    split <;> simp
  have hts := tensorDensity_prod_sum w (fun f => outProb (K f j) j (s f) (u f))
    (fun f yf => reduceTo j (phaseKet (stageState (K f) (s f) yf)))
    (fun _ _ => reduce_pos j _)
    (fun f => reduceTo j (phaseKet (advance (K f j) j (s f) (u f))))
    (fun _ => reduce_pos j _) hfac
  change (Complex.ofReal ((singleProb (jointQRStage K s) j u)⁻¹)) •
    (∑ y : ∀ f : F, ∀ i : Fin r, X f i,
      (Complex.ofReal (∏ f : F, w f (y f))) •
        tensorDensity (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (y f))))
          (fun f => reduce_pos j _)) = _
  have hts' : (∑ y : ∀ f : F, ∀ i : Fin r, X f i,
      (Complex.ofReal (∏ f : F, w f (y f))) •
        tensorDensity (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (y f))))
          (fun f => reduce_pos j _)) =
      (Complex.ofReal (∏ f : F, outProb (K f j) j (s f) (u f))) •
        tensorDensity (fun f => reduceTo j (phaseKet (advance (K f j) j (s f) (u f))))
          (fun f => reduce_pos j _) := by
    simpa only [Complex.ofReal_prod] using hts
  rw [hts', ← jointQR_singleProb K s j u, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

theorem jointQR_singleS (j : Fin r) :
    (∑ u : ∀ f : F, X f j,
      singleProb (jointQRStage K s) j u *
        vonNeumann (singleOp (jointQRStage K s) j u) (singleOp_pos (jointQRStage K s) j u)) =
    ∑ f : F, factorSingleS (K f) (s f) j := by
  have htr1 (t : PhaseState (Fin r)) : trState (reduceTo j (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t j
  have hterm (u : ∀ f : F, X f j) :
      singleProb (jointQRStage K s) j u *
        vonNeumann (singleOp (jointQRStage K s) j u) (singleOp_pos (jointQRStage K s) j u) =
      (∏ f : F, outProb (K f j) j (s f) (u f)) *
        ∑ f : F, partyS univ (advance (K f j) j (s f) (u f)).a j := by
    have hsp_nn : 0 ≤ singleProb (jointQRStage K s) j u :=
      sum_nonneg fun x _ => (jointQRStage K s).nn x
    rcases hsp_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      have hp0 : (∏ f : F, outProb (K f j) j (s f) (u f)) = 0 := by
        rw [← jointQR_singleProb K s j u, ← h0]
      rw [hp0, zero_mul]
    · have hop := jointQR_singleOp K s j u hpos
      have hvn : vonNeumann (singleOp (jointQRStage K s) j u)
          (singleOp_pos (jointQRStage K s) j u) =
          vonNeumann (tensorDensity
            (fun f => reduceTo j (phaseKet (advance (K f j) j (s f) (u f))))
            (fun f => reduce_pos j _)) (tensorDensity_pos _ _) := by
        congr 1
      rw [hvn, tensorDensity_vonNeumann _ _ (fun f => htr1 _), jointQR_singleProb K s j u]
      congr 1
      exact sum_congr rfl fun f _ => marginal_S (advance (K f j) j (s f) (u f)) j
  simp_rw [hterm]
  rw [sum_prod_single (fun f => outProb (K f j) j (s f))
    (fun f => outProb_total (K f j) j (s f))
    (fun f u => partyS univ (advance (K f j) j (s f) u).a j)]
  rfl

theorem joint_qr_flow {R : Fin r → ℝ}
    (hR : SWFeasible (jointQRStage K s) R) :
    Flow univ (∑ f : F, evalAt (s f).a) (∑ f : F, stageColl (K f) (s f))
      (shannon (jointQRStage K s).P - ∑ i, R i) := by
  have hw_in : mix (fun _ : F => (1 : ℝ)) (fun f => evalAt (s f).a) =
      ∑ f : F, evalAt (s f).a := by
    funext g; simp [mix, Finset.sum_apply]
  have hw_out : mix (fun _ : F => (1 : ℝ)) (fun f => stageColl (K f) (s f)) =
      ∑ f : F, stageColl (K f) (s f) := by
    funext g; simp [mix, Finset.sum_apply]
  have hfl := records_program (w := fun _ : F => (1 : ℝ))
    (a := fun f => (s f).a) (D := fun f => factorOwn (K f) (s f))
    (X := fun f => stageColl (K f) (s f))
    R
    (fun f => factorMutual (K f) (s f))
    (fun f => factorSingleS (K f) (s f))
    (fun f i => shannon (outProb (K f i) i (s f)))
    (fun f => factorStepH (K f) (s f))
    (fun _ => zero_le_one)
    (fun f => factor_trial (K f) (s f))
    (fun f => factorStepH_zero (K f) (s f))
    (fun f i => factor_receiver_info (K f) (s f) i)
    (fun j => by
      have hcomp := (condSW_complement (jointQRStage K s) j).symm.trans_le
        (hR j (univ.erase j) (Subset.refl _))
      have hsh_u : shannon (singleProb (jointQRStage K s) j) =
          ∑ f : F, shannon (outProb (K f j) j (s f)) := by
        unfold shannon
        simp_rw [jointQR_singleProb K s j]
        exact shannon_prod (fun f => outProb (K f j) j (s f))
          (fun f => outProb_total (K f j) j (s f))
      rw [jointQR_shannon, jointQR_condS, hsh_u, jointQR_singleS] at hcomp
      simp only [one_mul, mix]
      linarith)
  simp only [one_mul] at hfl
  rwa [hw_in, hw_out, ← jointQR_shannon K s] at hfl

end MultiFactor
end
end S7
