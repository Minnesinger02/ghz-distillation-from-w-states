module

public import S7.MarginalStep
public import S7.SalekWinter

/-! Simultaneous product pure instruments on a single W-family factor,
connecting the sequential entropy chain, the instrument tree Trial, and
the simultaneous conditional output states on all parties. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexOrder
noncomputable section

section SingleFactor
variable {r : ℕ} {X : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev Prefix (X : Fin r → Type) (m : ℕ) : Type :=
  ∀ j : {j : Fin r // j.val < m}, X j.1

def zeroPrefix (X : Fin r → Type) : Prefix X 0 :=
  fun j => (Nat.not_lt_zero j.1.val j.2).elim

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem zeroPrefix_eq (z : Prefix X 0) : z = zeroPrefix X :=
  funext fun j => (Nat.not_lt_zero j.1.val j.2).elim

omit [∀ i, DecidableEq (X i)] in
theorem sum_prefix_zero {M : Type*} [AddCommMonoid M] (f : Prefix X 0 → M) :
    (∑ z : Prefix X 0, f z) = f (zeroPrefix X) := by
  rw [sum_eq_single (zeroPrefix X) (fun z _ hz => (hz (zeroPrefix_eq z)).elim)
    (fun h => (h (mem_univ _)).elim)]

def stepEquiv (X : Fin r → Type) {m : ℕ} (hm : m < r) :
    Prefix X m × X ⟨m, hm⟩ ≃ Prefix X (m + 1) where
  toFun p j :=
    if h : j.1.val < m then p.1 ⟨j.1, h⟩
    else cast (congrArg X (Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.2 h).symm)) p.2
  invFun z :=
    (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩, z ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩)
  left_inv p := by
    refine Prod.ext (funext fun j => by simp [j.2]) ?_
    simp
  right_inv z := by
    funext ⟨j, hj⟩
    by_cases h : j.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have he : j = ⟨m, hm⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt hj h)
      subst he
      rfl

def fullEquiv (X : Fin r → Type) : Prefix X r ≃ (∀ i : Fin r, X i) where
  toFun z i := z ⟨i, i.isLt⟩
  invFun x j := x j.1
  left_inv z := by funext ⟨j, _⟩; rfl
  right_inv x := by funext i; rfl

def histState (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) :
    ∀ m : ℕ, Prefix X m → PhaseState (Fin r)
  | 0, _ => s
  | m + 1, z =>
    if hm : m < r then
      let p := (stepEquiv X hm).symm z
      advance (K ⟨m, hm⟩) ⟨m, hm⟩ (histState K s m p.1) p.2
    else
      histState K s m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩)

def histProb (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) :
    ∀ m : ℕ, Prefix X m → ℝ
  | 0, _ => 1
  | m + 1, z =>
    if hm : m < r then
      let p := (stepEquiv X hm).symm z
      histProb K s m p.1 * outProb (K ⟨m, hm⟩) ⟨m, hm⟩ (histState K s m p.1) p.2
    else
      histProb K s m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩)

variable (K : ∀ i, QR (X i)) (s : PhaseState (Fin r))

omit [∀ i, DecidableEq (X i)] in
theorem histState_step {m : ℕ} (hm : m < r) (p : Prefix X m × X ⟨m, hm⟩) :
    histState K s (m + 1) (stepEquiv X hm p) =
      advance (K ⟨m, hm⟩) ⟨m, hm⟩ (histState K s m p.1) p.2 := by
  change (if h : m < r then
    advance (K ⟨m, h⟩) ⟨m, h⟩ (histState K s m ((stepEquiv X h).symm (stepEquiv X hm p)).1)
      ((stepEquiv X h).symm (stepEquiv X hm p)).2
    else _) = _
  rw [dite_eq_left_of_eq_true (eq_true hm), Equiv.symm_apply_apply]

omit [∀ i, DecidableEq (X i)] in
theorem histProb_step {m : ℕ} (hm : m < r) (p : Prefix X m × X ⟨m, hm⟩) :
    histProb K s (m + 1) (stepEquiv X hm p) =
      histProb K s m p.1 * outProb (K ⟨m, hm⟩) ⟨m, hm⟩ (histState K s m p.1) p.2 := by
  change (if h : m < r then
    histProb K s m ((stepEquiv X h).symm (stepEquiv X hm p)).1 *
      outProb (K ⟨m, h⟩) ⟨m, h⟩
        (histState K s m ((stepEquiv X h).symm (stepEquiv X hm p)).1)
        ((stepEquiv X h).symm (stepEquiv X hm p)).2
    else _) = _
  rw [dite_eq_left_of_eq_true (eq_true hm), Equiv.symm_apply_apply]

omit [∀ i, DecidableEq (X i)] in
theorem histProb_nn : ∀ (m : ℕ) (z : Prefix X m), 0 ≤ histProb K s m z
  | 0, _ => zero_le_one
  | m + 1, z => by
    change 0 ≤ (if hm : m < r then _ else _)
    split
    · exact mul_nonneg (histProb_nn m _) (outProb_nn _ _ _ _)
    · exact histProb_nn m _

omit [∀ i, DecidableEq (X i)] in
theorem histProb_total : ∀ m : ℕ, m ≤ r → ∑ z : Prefix X m, histProb K s m z = 1
  | 0, _ => by
    rw [sum_prefix_zero]
    rfl
  | m + 1, hm => by
    have hlt : m < r := Nat.lt_of_succ_le hm
    rw [← (stepEquiv X hlt).sum_comp]
    simp_rw [histProb_step K s hlt]
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, outProb_total, mul_one]
    exact histProb_total m (le_of_lt hlt)

omit [∀ i, DecidableEq (X i)] in
theorem hist_mean (j : Fin r) :
    ∀ m : ℕ, m ≤ j.val →
      meanOf (histProb K s m) (fun y => marginal (histState K s m y) j) (marginal s j)
  | 0, _ => by
    intro T
    rw [sum_prefix_zero]
    change obs (marginal s j) T = 1 * obs (marginal s j) T
    ring
  | m + 1, hm => by
    have hlt : m < r := lt_of_lt_of_le (Nat.lt_of_succ_le hm) j.isLt.le
    have hij : j ≠ ⟨m, hlt⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    intro T
    rw [hist_mean j m (Nat.le_of_succ_le hm) T, ← (stepEquiv X hlt).sum_comp]
    simp_rw [histProb_step K s hlt, histState_step K s hlt, mul_assoc]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    dsimp only
    rw [← mul_sum, spectator_mean (K ⟨m, hlt⟩) ⟨m, hlt⟩ (histState K s m y) hij T]

def prefixOp (K : ∀ i, QR (X i)) :
    ∀ m : ℕ, Prefix X m → (Qubits (Fin r) →L[ℂ] Qubits (Fin r))
  | 0, _ => 1
  | m + 1, z =>
    if hm : m < r then
      let p := (stepEquiv X hm).symm z
      atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2) * prefixOp K m p.1
    else
      prefixOp K m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩)

omit [∀ i, DecidableEq (X i)] in
theorem prefixOp_ket : ∀ (m : ℕ) (z : Prefix X m),
    prefixOp K m z (phaseKet s) =
      (↑(√(histProb K s m z)) : ℂ) • phaseKet (histState K s m z)
  | 0, _ => by
    change phaseKet s = (↑(√(1 : ℝ)) : ℂ) • phaseKet s
    simp
  | m + 1, z => by
    by_cases hm : m < r
    · obtain ⟨p, rfl⟩ := (stepEquiv X hm).surjective z
      have hop : prefixOp K (m + 1) (stepEquiv X hm p) =
          atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2) * prefixOp K m p.1 := by
        change (if h : m < r then
          atSite ⟨m, h⟩ (triangular (K ⟨m, h⟩).toTri ((stepEquiv X h).symm (stepEquiv X hm p)).2) *
            prefixOp K m ((stepEquiv X h).symm (stepEquiv X hm p)).1
          else _) = _
        rw [dite_eq_left_of_eq_true (eq_true hm), Equiv.symm_apply_apply]
      rw [hop, histProb_step K s hm, histState_step K s hm]
      change atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2)
        (prefixOp K m p.1 (phaseKet s)) = _
      rw [prefixOp_ket m p.1, map_smul, branch_action, smul_smul, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (histProb_nn K s m p.1)]
    · have hop : prefixOp K (m + 1) z =
          prefixOp K m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
        change (if h : m < r then _ else _) = _
        exact dite_eq_right_of_eq_false (eq_false hm)
      have hpr : histProb K s (m + 1) z =
          histProb K s m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
        change (if h : m < r then _ else _) = _
        exact dite_eq_right_of_eq_false (eq_false hm)
      have hst : histState K s (m + 1) z =
          histState K s m (fun j => z ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
        change (if h : m < r then _ else _) = _
        exact dite_eq_right_of_eq_false (eq_false hm)
      rw [hop, hpr, hst]
      exact prefixOp_ket m _

def stageProb (x : ∀ i : Fin r, X i) : ℝ :=
  histProb K s r ((fullEquiv X).symm x)

def stageState (x : ∀ i : Fin r, X i) : PhaseState (Fin r) :=
  histState K s r ((fullEquiv X).symm x)

def stageOp (x : ∀ i : Fin r, X i) : Qubits (Fin r) →L[ℂ] Qubits (Fin r) :=
  prefixOp K r ((fullEquiv X).symm x)

omit [∀ i, DecidableEq (X i)] in
theorem stageProb_nn (x : ∀ i : Fin r, X i) : 0 ≤ stageProb K s x :=
  histProb_nn K s r _

omit [∀ i, DecidableEq (X i)] in
theorem stageProb_total : ∑ x : ∀ i : Fin r, X i, stageProb K s x = 1 := by
  unfold stageProb
  rw [(fullEquiv X).symm.sum_comp (histProb K s r)]
  exact histProb_total K s r le_rfl

omit [∀ i, DecidableEq (X i)] in
theorem stage_ket (x : ∀ i : Fin r, X i) :
    stageOp K x (phaseKet s) =
      (↑(√(stageProb K s x)) : ℂ) • phaseKet (stageState K s x) :=
  prefixOp_ket K s r ((fullEquiv X).symm x)

def stageColl : Collection (Fin r) :=
  mix (stageProb K s) (fun x => evalAt (stageState K s x).a)

def remColl (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) :
    ∀ (_ m : ℕ), Prefix X m → Collection (Fin r)
  | 0, m, z => evalAt (histState K s m z).a
  | d + 1, m, y =>
    if hm : m < r then
      mix (outProb (K ⟨m, hm⟩) ⟨m, hm⟩ (histState K s m y))
        (fun x => remColl K s d (m + 1) (stepEquiv X hm (y, x)))
    else
      evalAt (histState K s m y).a

def remOwn (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) :
    ∀ (_ m : ℕ), Prefix X m → (Fin r → ℝ)
  | 0, _, _ => 0
  | d + 1, m, y =>
    if hm : m < r then
      let i : Fin r := ⟨m, hm⟩
      own (aligned (K i) (histState K s m y)) univ i (histState K s m y).a
        (fun x => remOwn K s d (m + 1) (stepEquiv X hm (y, x)))
    else
      0

omit [∀ i, DecidableEq (X i)] in
theorem rem_trial : ∀ (d m : ℕ), m + d = r → ∀ (y : Prefix X m),
    Trial univ (histState K s m y).a (remColl K s d m y) (remOwn K s d m y)
  | 0, m, _, y => by
    unfold remColl remOwn
    exact Trial.leaf (histState K s m y).valid
  | d + 1, m, hmd, y => by
    have hm : m < r := by omega
    simp only [remColl, remOwn, hm, ↓reduceDIte]
    let i : Fin r := ⟨m, hm⟩
    refine Trial.measure (aligned (K i) (histState K s m y)) (mem_univ i)
      (histState K s m y).valid (fun x => ?_)
    have hst : (histState K s (m + 1) (stepEquiv X hm (y, x))).a =
        child (aligned (K i) (histState K s m y)) univ i (histState K s m y).a x := by
      rw [histState_step K s hm]
      rfl
    rw [← hst]
    exact rem_trial d (m + 1) (by omega) (stepEquiv X hm (y, x))

theorem rem_weighted_coll : ∀ (d m : ℕ), m + d = r → ∀ (f : Obs (Fin r)),
    (∑ y : Prefix X m, histProb K s m y * remColl K s d m y f) = stageColl K s f
  | 0, m, hmd, f => by
    have hm : m = r := by omega
    subst hm
    simp only [remColl, evalAt, stageColl, mix, stageProb, stageState]
    rw [← (fullEquiv X).sum_comp]
    exact sum_congr rfl fun z _ => by simp
  | d + 1, m, hmd, f => by
    have hm : m < r := by omega
    rw [← rem_weighted_coll d (m + 1) (by omega) f]
    rw [← (stepEquiv X hm).sum_comp
      (fun z => histProb K s (m + 1) z * remColl K s d (m + 1) z f),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    simp only [remColl, hm, ↓reduceDIte, mix, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [histProb_step K s hm, mul_assoc]

def factorOwn (i : Fin r) : ℝ :=
  ∑ y : Prefix X i.val, histProb K s i.val y *
    (partyS univ (histState K s i.val y).a i -
      ∑ x : X i, outProb (K i) i (histState K s i.val y) x *
        partyS univ (advance (K i) i (histState K s i.val y) x).a i)

theorem rem_weighted_own : ∀ (d m : ℕ), m + d = r → ∀ (j : Fin r),
    (∑ y : Prefix X m, histProb K s m y * remOwn K s d m y j) =
      if m ≤ j.val then factorOwn K s j else 0
  | 0, m, hmd, j => by
    have hm : m = r := by omega
    subst hm
    simp [remOwn, Nat.not_le.mpr j.isLt]
  | d + 1, m, hmd, j => by
    have hm : m < r := by omega
    let i : Fin r := ⟨m, hm⟩
    have hstep (y : Prefix X m) :
        histProb K s m y * remOwn K s (d + 1) m y j =
          (if j = i then histProb K s m y *
            (partyS univ (histState K s m y).a i -
              ∑ x : X i, outProb (K i) i (histState K s m y) x *
                partyS univ (advance (K i) i (histState K s m y) x).a i) else 0) +
          ∑ x : X i,
            (histProb K s m y * outProb (K i) i (histState K s m y) x) *
              remOwn K s d (m + 1) (stepEquiv X hm (y, x)) j := by
      simp only [remOwn, hm, ↓reduceDIte, own, mul_add, mul_sum]
      congr 1
      · split
        · next hji => subst j; rfl
        · simp
      · refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc]
        rfl
    simp_rw [hstep, sum_add_distrib]
    have htail : (∑ y : Prefix X m, ∑ x : X i,
        (histProb K s m y * outProb (K i) i (histState K s m y) x) *
          remOwn K s d (m + 1) (stepEquiv X hm (y, x)) j) =
        if m + 1 ≤ j.val then factorOwn K s j else 0 := by
      rw [← rem_weighted_own d (m + 1) (by omega) j,
        ← (stepEquiv X hm).sum_comp
          (fun z => histProb K s (m + 1) z * remOwn K s d (m + 1) z j),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      rw [histProb_step K s hm]
    rw [htail]
    by_cases hji : j = i
    · subst j
      have h1 : m ≤ i.val := le_rfl
      have h2 : ¬ (m + 1 ≤ i.val) := by change ¬ (m + 1 ≤ m); omega
      simp only [ite_true, h1, h2, ite_false, add_zero]
      rfl
    · have hval : j.val ≠ m := fun h => hji (Fin.ext h)
      have heqv : (m ≤ j.val) ↔ (m + 1 ≤ j.val) := by omega
      simp [hji, heqv]

theorem factor_trial : Trial univ s.a (stageColl K s) (factorOwn K s) := by
  have htr := rem_trial K s r 0 (Nat.zero_add r) (zeroPrefix X)
  have hc : remColl K s r 0 (zeroPrefix X) = stageColl K s := by
    funext f
    have hw := rem_weighted_coll K s r 0 (Nat.zero_add r) f
    rw [sum_prefix_zero] at hw
    have h1 : histProb K s 0 (zeroPrefix X) = 1 := rfl
    rw [h1, one_mul] at hw
    exact hw
  have ho : remOwn K s r 0 (zeroPrefix X) = factorOwn K s := by
    funext j
    have hw := rem_weighted_own K s r 0 (Nat.zero_add r) j
    rw [sum_prefix_zero] at hw
    have h1 : histProb K s 0 (zeroPrefix X) = 1 := rfl
    rw [h1, one_mul, ite_eq_left_iff.mpr (fun h => (h (Nat.zero_le _)).elim)] at hw
    exact hw
  have hs0 : (histState K s 0 (zeroPrefix X)).a = s.a := rfl
  rwa [hs0, hc, ho] at htr

def factorMutual (i : Fin r) : ℝ :=
  shannon (outProb (K i) i s) -
    ∑ y : Prefix X i.val, histProb K s i.val y *
      shannon (outProb (K i) i (histState K s i.val y))

def factorSingleS (i : Fin r) : ℝ :=
  ∑ x : X i, outProb (K i) i s x * partyS univ (advance (K i) i s x).a i

def factorStepH (m : ℕ) : ℝ :=
  shannon (histProb K s m)

omit [∀ i, DecidableEq (X i)] in
theorem factorStepH_zero : factorStepH K s 0 = 0 := by
  unfold factorStepH shannon
  rw [sum_prefix_zero]
  change negMulLog 1 = 0
  simp

theorem factor_receiver_info (i : Fin r) :
    ReceiverInfo (partyS univ s.a i) (factorOwn K s i) (factorMutual K s i)
      (factorSingleS K s i) (shannon (outProb (K i) i s))
      (factorStepH K s i.val) (factorStepH K s (i.val + 1)) := by
  have hri := ReceiverInfo.fromChannel
    (triChannel (K i).toTri)
    (histProb K s i.val)
    (histProb_nn K s i.val)
    (histProb_total K s i.val (le_of_lt i.isLt))
    (fun y => marginal (histState K s i.val y) i)
    (marginal s i)
    (hist_mean K s i i.val le_rfl)
    (fun y => marginal_one (histState K s i.val y) i)
    (outProb (K i) i s)
    (outProb_nn (K i) i s)
    (fun y => outProb (K i) i (histState K s i.val y))
    (fun y => outProb_nn (K i) i (histState K s i.val y))
    (fun x => marginal (advance (K i) i s x) i)
    (fun y x => marginal (advance (K i) i (histState K s i.val y) x) i)
    (own_split (K i) i s)
    (fun y => own_split (K i) i (histState K s i.val y))
    (fun x => marginal_one (advance (K i) i s x) i)
    (fun y x => marginal_one (advance (K i) i (histState K s i.val y) x) i)
  have hsh : shannon (fun z : Prefix X i.val × X i =>
      histProb K s i.val z.1 * outProb (K i) i (histState K s i.val z.1) z.2) =
      factorStepH K s (i.val + 1) := by
    unfold factorStepH shannon
    rw [← (stepEquiv X i.isLt).sum_comp]
    refine sum_congr rfl fun p _ => ?_
    rw [histProb_step K s i.isLt]
  simp only [marginal_S] at hri
  rw [hsh] at hri
  exact hri

theorem prefix_single_obs (i : Fin r) (u : X i) (T : Qubit →L[ℂ] Qubit) :
    ∀ (m : ℕ) (hlo : i.val < m), m ≤ r →
      (∑ z ∈ univ.filter (fun z : Prefix X m => z ⟨i, hlo⟩ = u),
        histProb K s m z * obs (marginal (histState K s m z) i) T) =
      outProb (K i) i s u * obs (marginal (advance (K i) i s u) i) T
  | 0, hlo, _ => (Nat.not_lt_zero _ hlo).elim
  | m + 1, hlo, hhi => by
    have hm : m < r := Nat.lt_of_succ_le hhi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlo with hlo' | heq
    · rw [← prefix_single_obs i u T m hlo' (le_of_lt hm)]
      rw [sum_filter, sum_filter,
        ← (stepEquiv X hm).sum_comp
          (fun z : Prefix X (m + 1) =>
            if z ⟨i, hlo⟩ = u then
              histProb K s (m + 1) z * obs (marginal (histState K s (m + 1) z) i) T
            else 0),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      let k : Fin r := ⟨m, hm⟩
      have hik : i ≠ k := fun h => by
        have hv := congrArg Fin.val h
        dsimp [k] at hv
        omega
      have hpred (x : X k) :
          stepEquiv X hm (y, x) ⟨i, hlo⟩ = y ⟨i, hlo'⟩ :=
        dite_eq_left_of_eq_true (eq_true hlo')
      simp_rw [hpred]
      by_cases hy : y ⟨i, hlo'⟩ = u
      · simp only [hy, ite_true, histProb_step K s hm, histState_step K s hm]
        simp_rw [mul_assoc]
        rw [← mul_sum, spectator_mean (K k) k (histState K s m y) hik T]
      · simp [hy]
    · subst heq
      rw [own_split (K i) i s u T, hist_mean K s i i.val le_rfl]
      simp_rw [← own_split (K i) i _ u T]
      rw [sum_filter,
        ← (stepEquiv X i.isLt).sum_comp
          (fun z : Prefix X (i.val + 1) =>
            if z ⟨i, hlo⟩ = u then
              histProb K s (i.val + 1) z * obs (marginal (histState K s (i.val + 1) z) i) T
            else 0),
        Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      have hstep (x : X i) :
          (if stepEquiv X i.isLt (y, x) ⟨i, hlo⟩ = u then
            histProb K s (i.val + 1) (stepEquiv X i.isLt (y, x)) *
              obs (marginal (histState K s (i.val + 1) (stepEquiv X i.isLt (y, x))) i) T
          else 0) =
          if x = u then
            histProb K s i.val y *
              (outProb (K i) i (histState K s i.val y) x *
                obs (marginal (advance (K i) i (histState K s i.val y) x) i) T)
          else 0 := by
        have hx : stepEquiv X i.isLt (y, x) ⟨i, hlo⟩ = x :=
          congrArg Prod.snd ((stepEquiv X i.isLt).left_inv (y, x))
        rw [hx]
        split
        · rw [histProb_step K s i.isLt, histState_step K s i.isLt, mul_assoc]
        · rfl
      simp_rw [hstep]
      simp

theorem stage_single_trace (i : Fin r) (u : X i) (T : Qubit →L[ℂ] Qubit) :
    (∑ x ∈ univ.filter (fun x : ∀ k, X k => x i = u),
      stageProb K s x * trState (reduceTo i (phaseKet (stageState K s x))) T) =
    outProb (K i) i s u * trState (reduceTo i (phaseKet (advance (K i) i s u))) T := by
  have hp := prefix_single_obs K s i u T r i.isLt le_rfl
  simp only [marginal, spectral_obs] at hp
  rw [← hp, sum_filter, sum_filter,
    ← (fullEquiv X).sum_comp
      (fun x : ∀ k, X k =>
        if x i = u then
          stageProb K s x * trState (reduceTo i (phaseKet (stageState K s x))) T
        else 0)]
  refine sum_congr rfl fun z _ => ?_
  have hz : fullEquiv X z i = z ⟨i, i.isLt⟩ := rfl
  rw [hz]
  split
  · unfold stageProb stageState
    rw [Equiv.symm_apply_apply]
  · rfl

theorem stage_single_prob (i : Fin r) (u : X i) :
    (∑ x ∈ univ.filter (fun x : ∀ k, X k => x i = u), stageProb K s x) =
      outProb (K i) i s u := by
  have h := stage_single_trace K s i u 1
  have h1 (t : PhaseState (Fin r)) : trState (reduceTo i (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo i (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t i
  simpa only [h1, mul_one] using h

theorem trState_inj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] {A B : E →L[ℂ] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ∀ T, trState A T = trState B T) : A = B := by
  have hs := (hA.sub hB).isSymmetric
  let e := hs.eigenvectorBasis rfl
  let p := hs.eigenvalues rfl
  have hd (j) : p j = 0 := by
    have ht := trace_diagonal (A - B) e p (hs.apply_eigenvectorBasis rfl)
      (rankOne ℂ (e j) (e j))
    rw [trState_sub, h, sub_self, sum_eq_single j] at ht
    · simpa [overlap_effect, inner_self_eq_norm_sq_to_K,
        e.orthonormal.norm_eq_one] using ht.symm
    · intro k _ hk
      simp [overlap_effect, e.orthonormal.inner_eq_zero (Ne.symm hk)]
    · simp
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.coe_injective
  refine e.toBasis.ext fun j => ?_
  change (A - B).toLinearMap (e j) = 0
  rw [hs.apply_eigenvectorBasis rfl j]
  change (p j : ℂ) • e j = 0
  rw [hd j]
  simp

theorem stage_single_op (i : Fin r) (u : X i) :
    (∑ x ∈ univ.filter (fun x : ∀ k, X k => x i = u),
      (stageProb K s x : ℂ) • reduceTo i (phaseKet (stageState K s x))) =
    (outProb (K i) i s u : ℂ) • reduceTo i (phaseKet (advance (K i) i s u)) := by
  have hpos1 : 0 ≤ ∑ x ∈ univ.filter (fun x : ∀ k, X k => x i = u),
      (stageProb K s x : ℂ) • reduceTo i (phaseKet (stageState K s x)) :=
    sum_nonneg fun x _ => smul_op_nonneg (stageProb_nn K s x) (reduce_pos _ _)
  have hpos2 : 0 ≤ (outProb (K i) i s u : ℂ) • reduceTo i (phaseKet (advance (K i) i s u)) :=
    smul_op_nonneg (outProb_nn (K i) i s u) (reduce_pos _ _)
  refine trState_inj (IsSelfAdjoint.of_nonneg hpos1) (IsSelfAdjoint.of_nonneg hpos2) fun T => ?_
  rw [trState_finset_sum, trState_smul_real]
  simp_rw [trState_smul_real]
  exact stage_single_trace K s i u T

end SingleFactor
end
end S7
