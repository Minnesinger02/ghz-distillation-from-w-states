module

public import S7.PureStage
public import S7.ScopeExamples
public import S7.OrbitProtocol

/-! The full physical pure-instrument recursion of Section 6 on W-family
factors with arbitrary finite-dimensional Hilbert-space pure instruments
and all-subset Salek-Winter rate constraints, establishing Theorem 2
(exact supremum on symmetric W states) and the recursion part of
Corollary 9 (exact supremum per factor on full permutation orbits). -/
@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

abbrev PhaseObs (r : ℕ) := PhaseState (Fin r) → ℝ
abbrev PhaseColl (r : ℕ) := PhaseObs r → ℝ

def phaseAt {r : ℕ} (s : PhaseState (Fin r)) : PhaseColl r :=
  fun g => g s

def phaseMix {r : ℕ} {κ : Type} [Fintype κ] (p : κ → ℝ) (X : κ → PhaseColl r) : PhaseColl r :=
  fun g => ∑ z, p z * X z g

def toColl {r : ℕ} (A : PhaseColl r) : Collection (Fin r) :=
  fun f => A (fun s => f s.a)

def qrStagePhaseColl {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) : PhaseColl r :=
  phaseMix (stageProb K s) (fun y => phaseAt (stageState K s y))

theorem toColl_qrStage {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) :
    toColl (qrStagePhaseColl K s) = stageColl K s := rfl

inductive PureRecursion (r : ℕ) : PhaseColl r → PhaseColl r → ℝ → Prop where
  | skip (A : PhaseColl r) :
      PureRecursion r A A 0
  | discard (s : PhaseState (Fin r)) :
      PureRecursion r (phaseAt s) 0 0
  | isometry {s t : PhaseState (Fin r)} (hp : SamePairs univ s.a t.a) :
      PureRecursion r (phaseAt s) (phaseAt t) 0
  | announce {X E : Fin r → Type}
      [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
      [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
      (M : ∀ i, Channel (X i) Qubit (E i)) (K : ∀ i, QR (X i))
      (s : PhaseState (Fin r))
      (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
        (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x)) :
      PureRecursion r (phaseAt s) (qrStagePhaseColl K s) 0
  | stage {F : Type} [Fintype F] [DecidableEq F]
      {X E : F → Fin r → Type}
      [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
      [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
      [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
      (M : ∀ f i, Channel (X f i) Qubit (E f i))
      (K : ∀ f i, QR (X f i))
      (s : F → PhaseState (Fin r))
      (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
        (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
      {R : Fin r → ℝ} (hR : SWFeasible (jointPureStage M s) R) :
      PureRecursion r
        (∑ f : F, phaseAt (s f))
        (∑ f : F, qrStagePhaseColl (K f) (s f))
        (shannon (jointPureStage M s).P - ∑ i, R i)
  | weight {A B : PhaseColl r} {g t : ℝ} (ht : 0 ≤ t) :
      PureRecursion r A B g →
      PureRecursion r (fun f => t * A f) (fun f => t * B f) (t * g)
  | group {A B C D : PhaseColl r} {g h : ℝ} :
      PureRecursion r A B g → PureRecursion r C D h →
      PureRecursion r (A + C) (B + D) (g + h)
  | next {A B C : PhaseColl r} {g h : ℝ} :
      PureRecursion r A B g → PureRecursion r B C h →
      PureRecursion r A C (g + h)

theorem pure_to_flow {r : ℕ} {A B : PhaseColl r} {g : ℝ}
    (h : PureRecursion r A B g) :
    Flow univ (toColl A) (toColl B) g := by
  induction h with
  | skip A => exact Flow.skip (toColl A)
  | discard s => exact Flow.discard s.valid
  | @isometry s t hp =>
    exact Flow.announce (Trial.basis s.valid t.valid hp (Trial.leaf t.valid))
  | announce M K s _ =>
    exact Flow.announce (factor_trial K s)
  | @stage F _ _ X E _ _ _ _ _ _ M K s hgram R hR =>
    have hin : toColl (∑ f : F, phaseAt (s f)) = ∑ f : F, evalAt (s f).a := by
      funext g; simp [toColl, phaseAt, evalAt, Finset.sum_apply]
    have hout : toColl (∑ f : F, qrStagePhaseColl (K f) (s f)) =
        ∑ f : F, stageColl (K f) (s f) := by
      funext g; simp [toColl, qrStagePhaseColl, stageColl, phaseMix, mix,
        phaseAt, evalAt, Finset.sum_apply]
    rw [hin, hout]
    exact joint_pure_flow M s K hgram hR
  | weight ht _ ih => exact Flow.weight ht ih
  | group _ _ ih₁ ih₂ => exact Flow.group ih₁ ih₂
  | next _ _ ih₁ ih₂ => exact Flow.next ih₁ ih₂

theorem pure_recursion_bound {r : ℕ} (hr : 2 ≤ r) {A B : PhaseColl r} {g : ℝ}
    (h : PureRecursion r A B g) :
    g + (toColl B) (potential univ) ≤ (toColl A) (potential univ) :=
  flow_bound (by simpa [Fintype.card_fin] using hr) (pure_to_flow h)

theorem pureRec_sum {r : ℕ} {κ : Type} (S : Finset κ)
    (X Y : κ → PhaseColl r) (g : κ → ℝ)
    (h : ∀ k ∈ S, PureRecursion r (X k) (Y k) (g k)) :
    PureRecursion r (∑ k ∈ S, X k) (∑ k ∈ S, Y k) (∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact PureRecursion.skip 0
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk, sum_insert hk]
    exact PureRecursion.group (h k (mem_insert_self k s))
      (ih fun k' hk' => h k' (mem_insert_of_mem hk'))

theorem pureRec_phaseMix {r : ℕ} {κ : Type} [Fintype κ]
    (p : κ → ℝ) (hp : ∀ z, 0 ≤ p z)
    (X Y : κ → PhaseColl r) (g : κ → ℝ)
    (h : ∀ z, PureRecursion r (X z) (Y z) (g z)) :
    PureRecursion r (phaseMix p X) (phaseMix p Y) (∑ z, p z * g z) := by
  have H := pureRec_sum univ (fun z => fun f => p z * X z f)
    (fun z => fun f => p z * Y z f) (fun z => p z * g z)
    (fun z _ => PureRecursion.weight (hp z) (h z))
  have hx : (∑ z : κ, fun f : PhaseObs r => p z * X z f) = phaseMix p X := by
    funext f; simp [phaseMix, Finset.sum_apply]
  have hy : (∑ z : κ, fun f : PhaseObs r => p z * Y z f) = phaseMix p Y := by
    funext f; simp [phaseMix, Finset.sum_apply]
  rwa [hx, hy] at H

section WeakRealization

theorem phasor_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : phasor (x : ℂ) = 1 := by
  unfold phasor
  by_cases h0 : (x : ℂ) = 0
  · simp [h0]
  · rw [ite_eq_right h0, Complex.norm_real, Real.norm_of_nonneg hx, div_self h0]

theorem phasor_startState {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : Valid univ a) :
    phasor (startState ha).z = 1 :=
  phasor_ofReal_nonneg (sqrt_nonneg _)

def weakQR (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : QR Bool where
  A _ := (↑((√(2 : ℝ))⁻¹) : ℂ)
  B b := if b then Complex.I * (↑(√(u / 2)) : ℂ) else -(Complex.I * (↑(√(u / 2)) : ℂ))
  C _ := (↑(√((1 - u) / 2)) : ℂ)
  col0 := by
    rw [Fintype.sum_bool]
    have h2 : Complex.normSq ((↑((√(2 : ℝ))⁻¹) : ℂ)) = 1 / 2 := by
      rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [h2]
    norm_num
  col1 := by
    rw [Fintype.sum_bool]
    have hb1 : Complex.normSq (Complex.I * (↑(√(u / 2)) : ℂ)) = u / 2 := by
      rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt (div_nonneg hu0 (by norm_num))]
    have hc1 : Complex.normSq ((↑(√((1 - u) / 2)) : ℂ)) = (1 - u) / 2 := by
      rw [Complex.normSq_ofReal,
        Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hu1) (by norm_num))]
    simp only [↓reduceIte, Bool.false_eq_true, Complex.normSq_neg, hb1, hc1]
    ring
  orth := by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, map_neg]
    ring
  diag₀ _ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
  diag₁ _ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]

theorem advance_weakQR_weights_of_u {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ : ι} {a c : ι → ℝ} (hw : WeakMove i₀ a c)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hau : a i₀ * u = a i₀ - c i₀) (b : Bool) :
    (advance (weakQR u hu0 hu1) i₀ (startState hw.ha) b).a = c := by
  let K := weakQR u hu0 hu1
  let s := startState hw.ha
  have hph : phasor s.z = 1 := phasor_startState hw.ha
  have hα : alpha (aligned K s) b = 1 / 2 := by
    simp only [alpha, aligned, hph, one_mul, K, weakQR, Complex.normSq_ofReal]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hγ : gamma (aligned K s) b = (1 - u) / 2 := by
    simp only [gamma, aligned, K, weakQR, Complex.normSq_ofReal]
    exact Real.mul_self_sqrt (div_nonneg (sub_nonneg.mpr hu1) (by norm_num))
  have hvm : vacuumMass (aligned K s) univ i₀ a b =
      (1 - (∑ j : ι, a j) + a i₀ * u) / 2 := by
    unfold vacuumMass vAmp
    have hvac_sq : vac univ a ^ 2 = 1 - ∑ j : ι, a j :=
      sq_sqrt (sub_nonneg.mpr hw.ha.norm)
    have hai_sq : √(a i₀) ^ 2 = a i₀ := sq_sqrt hw.pos.le
    have hu_sq : √(u * (1 / 2)) ^ 2 = u * (1 / 2) :=
      sq_sqrt (mul_nonneg hu0 (by norm_num))
    have h2_sq : (√(2 : ℝ))⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, sq_sqrt (by norm_num)]
      norm_num
    cases b <;> {
      simp only [aligned, hph, one_mul, K, weakQR, ↓reduceIte, Bool.false_eq_true,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring_nf
      rw [hvac_sq, hai_sq, hu_sq, h2_sq]
      ring }
  have hborn : born (aligned K s) univ i₀ a b = 1 / 2 := by
    unfold born
    rw [hvm, hα, hγ, sum_erase_eq_sub (mem_univ i₀)]
    ring
  funext j
  change child (aligned K s) univ i₀ a b j = c j
  unfold child
  rw [hborn, hα, hγ]
  by_cases hj : j = i₀
  · subst hj
    rw [ite_eq_left rfl]
    linarith [hau]
  · rw [ite_eq_right hj, hw.fixed j hj]
    ring

theorem advance_weakQR_weights {ι : Type} [Fintype ι] [DecidableEq ι]
    {i₀ : ι} {a c : ι → ℝ} (hw : WeakMove i₀ a c) (b : Bool) :
    let u := (a i₀ - c i₀) / a i₀
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hw.le) hw.pos.le
    have hu1 : u ≤ 1 := (div_le_one hw.pos).mpr (sub_le_self _ hw.nn)
    (advance (weakQR u hu0 hu1) i₀ (startState hw.ha) b).a = c := by
  intro u hu0 hu1
  exact advance_weakQR_weights_of_u hw u hu0 hu1 (mul_div_cancel₀ _ hw.pos.ne') b

abbrev OneSenderOut {r : ℕ} (i₀ i : Fin r) : Type :=
  { b : Bool // i ≠ i₀ → b = false }

theorem oneSenderOut_subsingleton {r : ℕ} (i₀ : Fin r) {k : Fin r} (hk : k ≠ i₀) :
    Subsingleton (OneSenderOut i₀ k) :=
  ⟨fun x y => Subtype.ext ((x.2 hk).trans (y.2 hk).symm)⟩

theorem oneSenderOut_nonempty {r : ℕ} (i₀ k : Fin r) :
    Nonempty (OneSenderOut i₀ k) :=
  ⟨⟨false, fun _ => rfl⟩⟩

def oneSenderBoolEquiv {r : ℕ} (i₀ : Fin r) : OneSenderOut i₀ i₀ ≃ Bool where
  toFun x := x.1
  invFun b := ⟨b, fun h => (h rfl).elim⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv _ := rfl

def oneSenderQR {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ} (hw : WeakMove i₀ a c) :
    ∀ i : Fin r, QR (OneSenderOut i₀ i) := fun i =>
  let u := (a i₀ - c i₀) / a i₀
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hw.le) hw.pos.le
  have hu1 : u ≤ 1 := (div_le_one hw.pos).mpr (sub_le_self _ hw.nn)
  { toTri := {
      A := fun x => if i = i₀ then (weakQR u hu0 hu1).A x.1 else 1
      B := fun x => if i = i₀ then (weakQR u hu0 hu1).B x.1 else 0
      C := fun x => if i = i₀ then (weakQR u hu0 hu1).C x.1 else 1
      col0 := by
        by_cases h : i = i₀
        · subst h
          simp only [↓reduceIte]
          rw [← (oneSenderBoolEquiv i).symm.sum_comp
            (fun x => Complex.normSq ((weakQR u hu0 hu1).A x.1))]
          exact (weakQR u hu0 hu1).col0
        · have := oneSenderOut_subsingleton i₀ h
          rw [Fintype.sum_subsingleton _ ⟨false, fun _ => rfl⟩]
          simp [h]
      col1 := by
        by_cases h : i = i₀
        · subst h
          simp only [↓reduceIte]
          rw [← (oneSenderBoolEquiv i).symm.sum_comp
            (fun x => Complex.normSq ((weakQR u hu0 hu1).B x.1) +
              Complex.normSq ((weakQR u hu0 hu1).C x.1))]
          exact (weakQR u hu0 hu1).col1
        · have := oneSenderOut_subsingleton i₀ h
          rw [Fintype.sum_subsingleton _ ⟨false, fun _ => rfl⟩]
          simp [h]
      orth := by
        by_cases h : i = i₀
        · subst h
          simp only [↓reduceIte]
          rw [← (oneSenderBoolEquiv i).symm.sum_comp
            (fun x => (weakQR u hu0 hu1).A x.1 * conj ((weakQR u hu0 hu1).B x.1))]
          exact (weakQR u hu0 hu1).orth
        · simp [h] }
    diag₀ := fun x => by
      by_cases h : i = i₀
      · simp only [h, ↓reduceIte]
        exact (weakQR u hu0 hu1).diag₀ x.1
      · simp [h]
    diag₁ := fun x => by
      by_cases h : i = i₀
      · simp only [h, ↓reduceIte]
        exact (weakQR u hu0 hu1).diag₁ x.1
      · simp [h] }

theorem advance_oneSenderQR_ne {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) {k : Fin r} (hk : k ≠ i₀)
    (t : PhaseState (Fin r)) (x : OneSenderOut i₀ k) :
    advance (oneSenderQR hw k) k t x = t := by
  have hop : outProb (oneSenderQR hw k) k t x = 1 := by
    have htot := outProb_total (oneSenderQR hw k) k t
    have := oneSenderOut_subsingleton i₀ hk
    rw [Fintype.sum_subsingleton _ x] at htot
    exact htot
  have hα : alpha (aligned (oneSenderQR hw k) t) x = 1 := by
    simp [alpha, aligned, oneSenderQR, hk, Complex.normSq_eq_norm_sq, phasor_unit]
  have hγ : gamma (aligned (oneSenderQR hw k) t) x = 1 := by
    simp [gamma, aligned, oneSenderQR, hk]
  have ha_eq : (advance (oneSenderQR hw k) k t x).a = t.a := by
    funext j
    change child (aligned (oneSenderQR hw k) t) univ k t.a x j = t.a j
    unfold child
    have hb1 : born (aligned (oneSenderQR hw k) t) univ k t.a x = 1 := hop
    rw [hb1, hα, hγ]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hz_eq : (advance (oneSenderQR hw k) k t x).z = t.z := by
    change (if outProb (oneSenderQR hw k) k t x = 0 then 1
      else nextVac (oneSenderQR hw k) k t x / ↑(√(outProb (oneSenderQR hw k) k t x))) = t.z
    rw [hop, aligned_vac]
    simp [oneSenderQR, hk]
  cases t
  unfold advance at ha_eq hz_eq ⊢
  congr

theorem advance_oneSenderQR_eq {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (x : OneSenderOut i₀ i₀) :
    (advance (oneSenderQR hw i₀) i₀ (startState hw.ha) x).a = c := by
  let u := (a i₀ - c i₀) / a i₀
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hw.le) hw.pos.le
  have hu1 : u ≤ 1 := (div_le_one hw.pos).mpr (sub_le_self _ hw.nn)
  have hA : (aligned (oneSenderQR hw i₀) (startState hw.ha)).A x =
      (aligned (weakQR u hu0 hu1) (startState hw.ha)).A x.1 := by
    simp [aligned, oneSenderQR, u]
  have hB : (aligned (oneSenderQR hw i₀) (startState hw.ha)).B x =
      (aligned (weakQR u hu0 hu1) (startState hw.ha)).B x.1 := by
    simp [aligned, oneSenderQR, u]
  have hC : (aligned (oneSenderQR hw i₀) (startState hw.ha)).C x =
      (aligned (weakQR u hu0 hu1) (startState hw.ha)).C x.1 := by
    simp [aligned, oneSenderQR, u]
  have hborn : born (aligned (oneSenderQR hw i₀) (startState hw.ha)) univ i₀ a x =
      born (aligned (weakQR u hu0 hu1) (startState hw.ha)) univ i₀ a x.1 := by
    simp [born, vacuumMass, vAmp, alpha, gamma, hA, hB, hC]
  have hchild : child (aligned (oneSenderQR hw i₀) (startState hw.ha)) univ i₀ a x =
      child (aligned (weakQR u hu0 hu1) (startState hw.ha)) univ i₀ a x.1 := by
    funext j
    simp [child, alpha, gamma, hA, hC, hborn]
  exact hchild.trans (advance_weakQR_weights hw x.1)

theorem stageState_oneSenderQR_weights {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (y : ∀ i : Fin r, OneSenderOut i₀ i) :
    (stageState (oneSenderQR hw) (startState hw.ha) y).a = c := by
  have hbefore : ∀ (n : ℕ), n ≤ i₀.val → ∀ (w : Prefix (OneSenderOut i₀) n),
      histState (oneSenderQR hw) (startState hw.ha) n w = startState hw.ha := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hni w
      have hnr : n < r := lt_of_lt_of_le (Nat.lt_of_succ_le hni) i₀.isLt.le
      obtain ⟨q, rfl⟩ := (stepEquiv (OneSenderOut i₀) hnr).surjective w
      rw [histState_step, ih (Nat.le_of_succ_le hni) q.1]
      have hne_n : (⟨n, hnr⟩ : Fin r) ≠ i₀ := fun he => by
        have hv := congrArg Fin.val he; dsimp at hv; omega
      exact advance_oneSenderQR_ne hw hne_n _ _
  have hafter : ∀ (m : ℕ), i₀.val < m → m ≤ r → ∀ (z : Prefix (OneSenderOut i₀) m),
      (histState (oneSenderQR hw) (startState hw.ha) m z).a = c := by
    intro m
    induction m with
    | zero => intro hlt _ _; exact (Nat.not_lt_zero _ hlt).elim
    | succ m ih =>
      intro hlt hle z
      have hm : m < r := Nat.lt_of_succ_le hle
      obtain ⟨p, rfl⟩ := (stepEquiv (OneSenderOut i₀) hm).surjective z
      rw [histState_step]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · have hik : (⟨m, hm⟩ : Fin r) ≠ i₀ := fun he => by
          have hv := congrArg Fin.val he; dsimp at hv; omega
        rw [advance_oneSenderQR_ne hw hik]
        exact ih hlt' (le_of_lt hm) p.1
      · have hik : (⟨m, hm⟩ : Fin r) = i₀ := Fin.ext heq.symm
        rw [hbefore m heq.ge p.1]
        subst hik
        exact advance_oneSenderQR_eq hw p.2
  exact hafter r i₀.isLt le_rfl ((fullEquiv (OneSenderOut i₀)).symm y)

def oneSenderPure {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ} (hw : WeakMove i₀ a c) :
    ∀ i : Fin r, Channel (OneSenderOut i₀ i) Qubit Qubit :=
  fun i => triChannel (oneSenderQR hw i).toTri

theorem one_sender_pure_achievable {r : ℕ} {F : Type} [Fintype F] [DecidableEq F]
    {i₀ : Fin r} {a c : F → Fin r → ℝ} (hw : ∀ f, WeakMove i₀ (a f) (c f))
    {g : ℝ} (hg : ∀ j : Fin r, j ≠ i₀ →
      g ≤ ∑ f : F, (partyS univ (a f) j - partyS univ (c f) j)) :
    PureRecursion r
      (∑ f : F, phaseAt (startState (hw f).ha))
      (∑ f : F, phaseAt (startState (weak_valid (hw f))))
      g := by
  let s : F → PhaseState (Fin r) := fun f => startState (hw f).ha
  let K : ∀ f : F, ∀ i : Fin r, QR (OneSenderOut i₀ i) := fun f => oneSenderQR (hw f)
  let M : ∀ f : F, ∀ i : Fin r, Channel (OneSenderOut i₀ i) Qubit Qubit :=
    fun f => oneSenderPure (hw f)
  have hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x) :=
    fun _ _ _ => rfl
  let S := jointPureStage M s
  have hsub : ∀ k : Fin r, k ≠ i₀ → Subsingleton (F → OneSenderOut i₀ k) := fun k hk => by
    have := oneSenderOut_subsingleton i₀ hk
    infer_instance
  have hinfo (j : Fin r) (hj : j ≠ i₀) :
      senderInfo S j = ∑ f : F, (partyS univ (a f) j - partyS univ (c f) j) := by
    have := hsub j hj
    let u₀ : F → OneSenderOut i₀ j := fun _ => Classical.choice (oneSenderOut_nonempty i₀ j)
    have hfilt : univ.filter (fun x : ∀ i : Fin r, F → OneSenderOut i₀ i => x j = u₀) = univ := by
      ext x
      simp [Subsingleton.elim (x j) u₀]
    have hsp1_pure : singleProb S j u₀ = 1 := by
      unfold singleProb
      rw [hfilt]
      exact S.total
    have hsp1_qr : singleProb (jointQRStage K s) j u₀ = 1 := by
      rw [← jointPure_singleProb_eq M s K hgram j]
      exact hsp1_pure
    have havg_eq : avgOp S j = singleOp S j u₀ := by
      unfold avgOp singleOp
      rw [hsp1_pure, hfilt, inv_one, Complex.ofReal_one, one_smul]
    have hpos_f (f : F) : 0 < outProb (K f j) j (s f) (u₀ f) := by
      have hop : outProb (K f j) j (s f) (u₀ f) = 1 := by
        have htot := outProb_total (K f j) j (s f)
        have := oneSenderOut_subsingleton i₀ hj
        rw [Fintype.sum_subsingleton _ (u₀ f)] at htot
        exact htot
      rw [hop]
      exact zero_lt_one
    have hvn_avg : vonNeumann (avgOp S j) (avgOp_pos S j) =
        ∑ f : F, partyS univ (a f) j := by
      have hop := jointPure_singleOp_eq M s K hgram j u₀ (by rw [hsp1_qr]; exact zero_lt_one)
      have hc : vonNeumann (avgOp S j) (avgOp_pos S j) =
          vonNeumann (piTensorDensity (fun f => pureSingleOp (M f) (s f) j (u₀ f))
            (fun f => pureSingleOp_pos (M f) (s f) j (u₀ f))) (piDensity_pos _ _) := by
        congr 1
        exact havg_eq.trans hop
      rw [hc, piDensity_vonNeumann _ _ (fun f =>
        pureSingleOp_trace1 (M f) (s f) (K f) (hgram f) j (u₀ f) (hpos_f f))]
      refine sum_congr rfl fun f _ => ?_
      rw [pureSingleOp_vonNeumann (M f) (s f) (K f) (hgram f) j (u₀ f) (hpos_f f)]
      exact (marginal_S _ j).trans (by rw [advance_oneSenderQR_ne (hw f) hj]; rfl)
    have hvn_cond : (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) =
        ∑ f : F, partyS univ (c f) j := by
      rw [jointPure_condS_eq M s K hgram j, jointQR_condS]
      refine sum_congr rfl fun f _ => ?_
      unfold stageColl mix evalAt ent
      have hterm (y : ∀ i, OneSenderOut i₀ i) :
          stageProb (K f) (s f) y * partyS univ (stageState (K f) (s f) y).a j =
            stageProb (K f) (s f) y * partyS univ (c f) j := by
        rw [stageState_oneSenderQR_weights (hw f) y]
      simp_rw [hterm]
      rw [← sum_mul, stageProb_total, one_mul]
    unfold senderInfo
    change vonNeumann (avgOp S j) (avgOp_pos S j) -
      (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) = _
    rw [hvn_avg, hvn_cond, ← sum_sub_distrib]
  let R : Fin r → ℝ := fun k => if k = i₀ then shannon S.P - g else 0
  have hR : SWFeasible S R := by
    intro j L hL
    by_cases hi : i₀ ∈ L
    · have hji : j ≠ i₀ := fun h => (mem_erase.mp (hL hi)).1 h.symm
      rw [condSW_of_mem S hsub j hi, hinfo j hji]
      have hsum : (∑ k ∈ L, R k) = shannon S.P - g := by
        rw [sum_eq_single i₀ (fun k _ hk => by simp [R, hk]) (fun h => (h hi).elim)]
        simp [R]
      rw [hsum]
      linarith [hg j hji]
    · rw [condSW_of_not_mem S hsub j hi,
        sum_eq_zero fun k hk => by
          have hki : k ≠ i₀ := fun h => hi (h ▸ hk)
          simp [R, hki]]
  have hsumR : shannon S.P - (∑ k : Fin r, R k) = g := by
    have hs : (∑ k : Fin r, R k) = shannon S.P - g := by simp [R]
    rw [hs]
    ring
  have hst := PureRecursion.stage M K s hgram hR
  rw [hsumR] at hst
  have hclean : PureRecursion r
      (∑ f : F, qrStagePhaseColl (K f) (s f))
      (∑ f : F, phaseAt (startState (weak_valid (hw f)))) 0 := by
    have hf (f : F) : PureRecursion r
        (qrStagePhaseColl (K f) (s f))
        (phaseAt (startState (weak_valid (hw f)))) 0 := by
      have hm := pureRec_phaseMix (stageProb (K f) (s f))
        (fun y => stageProb_nn (K f) (s f) y)
        (fun y => phaseAt (stageState (K f) (s f) y))
        (fun _ => phaseAt (startState (weak_valid (hw f))))
        (fun _ => 0)
        (fun y => PureRecursion.isometry (fun i _ k _ _ => by
          rw [stageState_oneSenderQR_weights (hw f) y]; rfl))
      have hmix_const : phaseMix (stageProb (K f) (s f))
          (fun _ => phaseAt (startState (weak_valid (hw f)))) =
          phaseAt (startState (weak_valid (hw f))) := by
        funext g
        simp [phaseMix, ← sum_mul, stageProb_total]
      have hm' : PureRecursion r (qrStagePhaseColl (K f) (s f))
          (phaseMix (stageProb (K f) (s f))
            (fun _ => phaseAt (startState (weak_valid (hw f)))))
          (∑ z, stageProb (K f) (s f) z * 0) := hm
      simpa only [mul_zero, sum_const_zero, hmix_const] using hm'
    simpa only [sum_const_zero] using
      pureRec_sum univ (fun f => qrStagePhaseColl (K f) (s f))
        (fun f => phaseAt (startState (weak_valid (hw f)))) (fun _ => 0)
        (fun f _ => hf f)
  simpa only [add_zero] using PureRecursion.next hst hclean

theorem decrease_pure_recursion {b : ℕ} {a c : ℕ → ℝ} {g : ℝ}
    (h : Decrease (range (b + 1)) a c g) :
    have ha : Valid univ (indexed (b + 1) a) := index_valid h.start
    have hc : Valid univ (indexed (b + 1) c) := by
      obtain ⟨i, hi, hp, hn, hl, hf⟩ := h.single
      let i₀ : Fin (b + 1) := ⟨i, mem_range.mp hi⟩
      have hw : WeakMove i₀ (indexed (b + 1) a) (indexed (b + 1) c) :=
        ⟨index_valid h.start, hp, hn, hl, fun k hk =>
          (hf k.val (mem_erase.mpr ⟨fun he => hk (Fin.ext he), mem_range.mpr k.isLt⟩)).1⟩
      exact weak_valid hw
    PureRecursion (b + 1)
      (phaseAt (startState ha))
      (phaseAt (startState hc))
      (g * log 2) := by
  intro ha hc
  obtain ⟨i, hi, hp, hn, hl, hf⟩ := h.single
  let i₀ : Fin (b + 1) := ⟨i, mem_range.mp hi⟩
  have hw : WeakMove i₀ (indexed (b + 1) a) (indexed (b + 1) c) :=
    ⟨ha, hp, hn, hl, fun k hk =>
      (hf k.val (mem_erase.mpr ⟨fun he => hk (Fin.ext he), mem_range.mpr k.isLt⟩)).1⟩
  have H := one_sender_pure_achievable (F := Unit) (fun _ => hw) (g := g * log 2)
    (fun j hj => by
      simp only [Fintype.sum_unique, index_party]
      exact (hf j.val (mem_erase.mpr ⟨fun he => hj (Fin.ext he), mem_range.mpr j.isLt⟩)).2)
  simpa only [Fintype.sum_unique] using H

theorem schedule_start {ι : Type} [DecidableEq ι] {P : Finset ι} {a c : ι → ℝ} {g : ℝ}
    (h : Schedule P a c g) : Valid P a := by
  cases h with
  | stop ha => exact ha
  | step h₁ _ => exact h₁.start

theorem schedule_pure_recursion {b : ℕ} {a c : ℕ → ℝ} {g : ℝ}
    (h : Schedule (range (b + 1)) a c g) :
    PureRecursion (b + 1) (phaseAt (startState (index_valid (schedule_start h)))) 0
      (g * log 2) := by
  induction h with
  | @stop a ha =>
    rw [zero_mul]
    exact PureRecursion.discard (startState (index_valid ha))
  | @step a a' c g₁ g₂ h₁ h₂ ih =>
    rw [add_mul]
    exact PureRecursion.next (decrease_pure_recursion h₁) ih

def pureSymRates (b : ℕ) : Set ℝ :=
  {g | PureRecursion (b + 1)
    (phaseAt (startState (initial_valid (Nat.succ_pos b)))) 0 (g * log 2)}

theorem scope_theorem {b : ℕ} (hb : 2 ≤ b) :
    IsLUB (pureSymRates b) (rate ((b : ℝ) + 1)) := by
  have hr : 2 ≤ Fintype.card (Fin (b + 1)) := by rw [Fintype.card_fin]; omega
  constructor
  · intro g hg
    have hfl : Flow univ (evalAt (initial (b + 1))) 0 (g * log 2) :=
      pure_to_flow hg
    have heval : initial (b + 1) =
        (fun _ : Fin (b + 1) => 1 / ((univ : Finset (Fin (b + 1))).card : ℝ)) := by
      funext _
      simp [initial]
    rw [heval] at hfl
    have hu := flow_W hr hfl
    simpa only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hu
  · intro R hR
    apply (grid_optimal hb).2.2
    rintro g ⟨c, hsch⟩
    have hp := schedule_pure_recursion hsch
    have hinit : startState (index_valid (schedule_start hsch)) =
        startState (initial_valid (Nat.succ_pos b)) := by
      have ha : indexed (b + 1) (fun _ => 1 / ((b : ℝ) + 1)) = initial (b + 1) := by
        funext j; simp [indexed, initial]
      congr 1
    rw [hinit] at hp
    exact hR hp

def phaseOrbit {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : PhaseColl r :=
  ∑ σ : Perm (Fin r), phaseAt (startState (perm_valid ha σ))

theorem toColl_phaseOrbit {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) :
    toColl (phaseOrbit ha) = orbit a := by
  funext f
  simp [toColl, phaseOrbit, phaseAt, orbit, startState, Finset.sum_apply]

theorem pooled_move_pure_recursion {b : ℕ} (hb : 0 < b)
    {i : Fin (b + 1)} {a c : Fin (b + 1) → ℝ} (hw : WeakMove i a c) :
    PureRecursion (b + 1) (phaseOrbit hw.ha) (phaseOrbit (weak_valid hw))
      ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * pay i a c / (b : ℝ)) := by
  have hc : Valid univ c := weak_valid hw
  let Group (s : Fin (b + 1)) := {σ : Perm (Fin (b + 1)) // σ i = s}
  have hgroup (s : Fin (b + 1)) :
      PureRecursion (b + 1)
        (∑ σ : Group s, phaseAt (startState (perm_valid hw.ha σ.1)))
        (∑ σ : Group s, phaseAt (startState (perm_valid hc σ.1)))
        ((∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ)) := by
    have hws (σ : Group s) : WeakMove s (permute a σ.1) (permute c σ.1) := by
      rcases σ with ⟨p, rfl⟩
      exact perm_move hw p
    refine one_sender_pure_achievable (F := Group s) hws
      (fun j hj => ?_)
    let d := fun k => partyS univ a k - partyS univ c k
    have ht := role_average i s j d hj
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ht
    have hrole : (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ) =
        roleSum i s j d := by
      have hbp : (b : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hbp, mul_comm (roleSum _ _ _ _), ht]
      simp only [inGroup, pay, d, sum_sub_distrib]
    rw [hrole]
    unfold roleSum
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun σ : Perm (Fin (b + 1)) => σ i = s)
        (univ.filter (fun σ : Perm (Fin (b + 1)) => σ i = s))
        (fun _ => by simp)]
    refine le_of_eq (sum_congr rfl fun σ _ => ?_)
    rw [perm_entropy, perm_entropy]
  have H := pureRec_sum univ
    (fun s => ∑ σ : Group s, phaseAt (startState (perm_valid hw.ha σ.1)))
    (fun s => ∑ σ : Group s, phaseAt (startState (perm_valid hc σ.1)))
    (fun s => (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ))
    (fun s _ => hgroup s)
  have hpart {v : Fin (b + 1) → ℝ} (hv : Valid univ v) :
      (∑ s : Fin (b + 1), ∑ σ : Group s, phaseAt (startState (perm_valid hv σ.1))) =
        phaseOrbit hv := by
    funext g
    simp only [Finset.sum_apply, phaseOrbit]
    let fiberEq : (Σ s : Fin (b + 1), Group s) ≃ Perm (Fin (b + 1)) := {
      toFun := fun p => p.2.1
      invFun := fun σ => ⟨σ i, ⟨σ, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl
      right_inv := fun _ => rfl }
    rw [← Fintype.sum_sigma
      (f := fun p : (Σ s : Fin (b + 1), Group s) =>
        phaseAt (startState (perm_valid hv p.2.1)) g),
      fiberEq.sum_comp (fun σ => phaseAt (startState (perm_valid hv σ)) g)]
  have hsum_cred :
      (∑ s : Fin (b + 1), (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ)) =
        (Fintype.card (Perm (Fin (b + 1))) : ℝ) * pay i a c / (b : ℝ) := by
    have he : (∑ s : Fin (b + 1), ∑ σ : Perm (Fin (b + 1)), inGroup i s σ) =
        (Fintype.card (Perm (Fin (b + 1))) : ℝ) := by
      rw [sum_comm]; simp [inGroup]
    rw [← sum_div, ← sum_mul, he]
  rwa [hpart hw.ha, hpart hc, hsum_cred] at H

theorem pooled_valid {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {g : ℝ}
    (h : Pooled a c g) : Valid univ a := by
  cases h with
  | stop ha => exact ha
  | move _ ha _ _ _ _ _ => exact ha

theorem pooled_pure_recursion {b : ℕ} (hb : 0 < b)
    {a c : Fin (b + 1) → ℝ} {g : ℝ} (h : Pooled a c g) :
    Valid univ c ∧
      PureRecursion (b + 1) (phaseOrbit (pooled_valid h)) 0
        ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * g / (b : ℝ)) := by
  induction h with
  | @stop a ha =>
    refine ⟨ha, ?_⟩
    rw [mul_zero, zero_div]
    have H := pureRec_sum univ
      (fun σ : Perm (Fin (b + 1)) => phaseAt (startState (perm_valid ha σ)))
      (fun _ => 0) (fun _ => 0)
      (fun σ _ => PureRecursion.discard _)
    simpa only [phaseOrbit, sum_const_zero] using H
  | @move a a' _ g i ha hp hn hl he _ ih =>
    obtain ⟨hc, ih_rec⟩ := ih
    refine ⟨hc, ?_⟩
    rw [mul_add, add_div]
    have hw : WeakMove i a a' := ⟨ha, hp, hn, hl, he⟩
    exact PureRecursion.next (pooled_move_pure_recursion hb hw) ih_rec

def pureOrbitRates {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : Set ℝ :=
  {g | PureRecursion r (phaseOrbit ha) 0 ((Fintype.card (Perm (Fin r)) : ℝ) * g)}

theorem orbit_recursion_optimal {b : ℕ} (hb : 0 < b)
    {a : Fin (b + 1) → ℝ} (ha : Valid univ a) :
    IsLUB (pureOrbitRates ha) (potential univ a) := by
  have hr : 2 ≤ Fintype.card (Fin (b + 1)) := by rw [Fintype.card_fin]; omega
  have hp : 0 < (Fintype.card (Perm (Fin (b + 1))) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbp : 0 < (b : ℝ) := by positivity
  constructor
  · intro g hg
    have hfl : Flow univ (orbit a) 0 ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * g) := by
      rw [← toColl_phaseOrbit ha]
      exact pure_to_flow hg
    exact (orbit_optimal ha hr).1 hfl
  · intro R hR
    have hbm1 : ((Fintype.card (Fin (b + 1)) : ℝ) - 1) = (b : ℝ) := by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply le_of_mul_le_mul_left (a := (b : ℝ)) _ hbp
    rw [← hbm1]
    apply (pooled_optimal ha hr).2
    rintro g ⟨c, hg⟩
    obtain ⟨_, hrec⟩ := pooled_pure_recursion hb hg
    have hv : g / (b : ℝ) ∈ pureOrbitRates ha := by
      change PureRecursion (b + 1) (phaseOrbit ha) 0
        ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * (g / (b : ℝ)))
      rw [← mul_div_assoc]
      exact hrec
    rw [hbm1, mul_comm _ R]
    exact (div_le_iff₀ hbp).mp (hR hv)

end WeakRealization
end
end S7
