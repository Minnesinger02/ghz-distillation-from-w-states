module

public import S7.Recorded
public import S7.OperatorEntropy

/-! The all-subset Salek-Winter rate constraints on a classical-quantum
stage output, automatic rate nonnegativity from singleton subsets, the
complement specialization, and exact single-sender optimality. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
noncomputable section

theorem relative_self {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype I] (P : EigenData H I) : relative P P = 0 := by
  unfold relative
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases h : i = j
  · subst j; simp
  simp [P.e.orthonormal.inner_eq_zero (Ne.symm h)]

def idChannel (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Channel Unit H H where
  K _ := ContinuousLinearMap.id ℂ H
  complete := by
    rw [Fintype.sum_unique, ContinuousLinearMap.adjoint_id]
    rfl

theorem same_obs_entropy {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype I] [Fintype J] (P : EigenData H I) (Q : EigenData H J)
    (h : obs P = obs Q) : vEntropy P = vEntropy Q := by
  have hle {A B : Type} [Fintype A] [Fintype B] (U : EigenData H A) (V : EigenData H B)
      (he : obs U = obs V) : vEntropy U ≤ vEntropy V := by
    let p : Unit → ℝ := fun _ => 1
    have hp : ∀ u, 0 ≤ p u := fun _ => zero_le_one
    have hm : meanOf p (fun _ => U) V := fun T => by simp [p, ← he]
    have hm0 : meanOf p (fun _ => U) U := fun T => by simp [p]
    have hpull : pull (idChannel H) = id := by
      funext T
      unfold pull idChannel
      rw [Fintype.sum_unique, ContinuousLinearMap.adjoint_id]
      rfl
    have hp1 : obs U = obs U ∘ pull (idChannel H) := by rw [hpull]; rfl
    have hq1 : obs U = obs V ∘ pull (idChannel H) := by rw [hpull, he]; rfl
    have hd := relative_dpi (idChannel H) hp1 hq1
      (mean_support hp hm () zero_lt_one) (mean_support hp hm0 () zero_lt_one)
    have hi := holevo_identity hm
    simp only [Fintype.sum_unique, p, one_mul, relative_self] at hd hi
    linarith
  exact le_antisymm (hle P Q h) (hle Q P h.symm)

theorem slot_adjoint_apply {Z E : Type} [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (z : Z) (w : BlocksOf Z E) :
    adjoint (slot E z).toContinuousLinearMap w = w z := by
  apply ext_inner_right ℂ
  intro u
  rw [adjoint_inner_left]
  change ⟪w, PiLp.single 2 z u⟫_ℂ = ⟪w z, u⟫_ℂ
  rw [PiLp.inner_apply, sum_eq_single z]
  · simp
  · intro z' _ hz'
    simp [Ne.symm hz']
  simp

theorem blocks_sum_apply {α Z E : Type} [Fintype Z] [NormedAddCommGroup E]
    (s : Finset α) (f : α → BlocksOf Z E) (z₀ : Z) :
    (∑ a ∈ s, f a) z₀ = ∑ a ∈ s, f a z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, PiLp.add_apply, ih]

def forgetChannel (Z E : Type) [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Channel Z (BlocksOf Z E) E where
  K z := adjoint (slot E z).toContinuousLinearMap
  complete := by
    ext w z₀
    simp only [sum_apply, comp_apply, adjoint_adjoint]
    change (∑ z : Z, slot E z (adjoint (slot E z).toContinuousLinearMap w)) z₀ = w z₀
    rw [blocks_sum_apply]
    simp only [slot_adjoint_apply]
    have hs : (∑ z : Z, (slot E z (w z)) z₀) =
        ∑ z : Z, (PiLp.single 2 z (w z) : BlocksOf Z E) z₀ := rfl
    rw [hs, sum_eq_single z₀]
    · simp
    · intro z _ hz; simp [hz]
    simp

theorem holevo_shannon {Z E : Type} [Fintype Z] [DecidableEq Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    (q : Z → ℝ) (hq : ∀ z, 0 ≤ q z)
    (A : Z → E →L[ℂ] E) (C : E →L[ℂ] E)
    (hA : ∀ z, 0 ≤ A z) (hn : ∀ z, trState (A z) 1 = 1) (hC : 0 ≤ C)
    (hm : ∀ T, trState C T = ∑ z, q z * trState (A z) T) :
    vonNeumann C hC - (∑ z, q z * vonNeumann (A z) (hA z)) ≤ shannon q := by
  let P := fun z => spectralData (A z) (hA z)
  let Q := spectralData C hC
  let δ : Z → Z → ℝ := fun z₀ z => if z = z₀ then 1 else 0
  have hδ (z₀ z : Z) : 0 ≤ δ z₀ z := by unfold δ; split <;> norm_num
  let B := fun z₀ => cq (δ z₀) (hδ z₀) P
  have hP1 (z : Z) : obs (P z) 1 = 1 := by rw [spectral_obs]; exact hn z
  have hB_ent (z₀ : Z) : vEntropy (B z₀) = vEntropy (P z₀) := by
    rw [cq_entropy (δ z₀) (hδ z₀) P hP1]
    have hs0 : shannon (δ z₀) = 0 := by
      unfold shannon δ
      refine sum_eq_zero fun z _ => ?_
      split <;> simp
    rw [hs0, zero_add]
    simp [δ]
  have hmB : meanOf q B (cq q hq P) := by
    intro S
    simp only [B, cq_obs, δ, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hmP : meanOf q P Q := by
    intro T
    simpa only [P, Q, spectral_obs] using hm T
  have hpull (z₀ : Z) : obs (P z₀) = obs (B z₀) ∘ pull (forgetChannel Z E) := by
    funext T
    rw [Function.comp_apply, cq_obs]
    simp only [δ, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    congr 1
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change ⟪T x, y⟫_ℂ =
      ⟪adjoint (slot E z₀).toContinuousLinearMap
        (pull (forgetChannel Z E) T (slot E z₀ x)), y⟫_ℂ
    rw [adjoint_inner_left, pull_inner]
    have hslot (z : Z) (u : E) :
        (forgetChannel Z E).K z (slot E z₀ u) = if z = z₀ then u else 0 := by
      change adjoint (slot E z).toContinuousLinearMap (slot E z₀ u) = _
      rw [slot_adjoint_apply]
      change (PiLp.single 2 z₀ u : BlocksOf Z E) z = _
      by_cases hz : z = z₀
      · subst z; simp
      · simp [hz]
    simp_rw [hslot]
    rw [sum_eq_single z₀]
    · simp [hslot]
    · intro z _ hz; simp [hz]
    simp
  have hd := holevo_dpi (forgetChannel Z E) hq hmB hmP hpull
  rw [cq_entropy q hq P hP1] at hd
  simp only [hB_ent] at hd
  unfold vonNeumann
  change vEntropy Q - ∑ z, q z * vEntropy (P z) ≤ shannon q
  linarith

structure StageOut (ι : Type) (X : ι → Type) (H : ι → Type)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)] where
  P : (∀ i, X i) → ℝ
  nn : ∀ x, 0 ≤ P x
  total : ∑ x, P x = 1
  B : ∀ j : ι, (∀ i, X i) → (H j →L[ℂ] H j)
  pos : ∀ j x, 0 ≤ B j x
  trace1 : ∀ j x, trState (B j x) 1 = 1

theorem smul_op_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) {A : E →L[ℂ] E} (hA : 0 ≤ A) : 0 ≤ (r : ℂ) • A := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro y
  obtain ⟨hy1, hy2⟩ := (isPositive_iff_complex A).mp (nonneg_iff_isPositive.mp hA) y
  change ↑(RCLike.re ⟪(r : ℂ) • A y, y⟫_ℂ) = ⟪(r : ℂ) • A y, y⟫_ℂ ∧
    0 ≤ RCLike.re ⟪(r : ℂ) • A y, y⟫_ℂ
  change ↑(RCLike.re ⟪A y, y⟫_ℂ) = ⟪A y, y⟫_ℂ at hy1
  change 0 ≤ RCLike.re ⟪A y, y⟫_ℂ at hy2
  rw [inner_smul_left, Complex.conj_ofReal]
  have hre : RCLike.re ((r : ℂ) * ⟪A y, y⟫_ℂ) = r * RCLike.re ⟪A y, y⟫_ℂ :=
    Complex.re_ofReal_mul r _
  rw [hre]
  refine ⟨?_, mul_nonneg hr hy2⟩
  rw [Complex.ofReal_mul, hy1]

theorem trState_smul_real {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (A T : E →L[ℂ] E) :
    trState ((r : ℂ) • A) T = r * trState A T := by
  unfold trState
  change (LinearMap.trace ℂ E (T.toLinearMap * ((r : ℂ) • A.toLinearMap))).re = _
  rw [mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem trState_finset_sum {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset α) (A : α → E →L[ℂ] E) (T : E →L[ℂ] E) :
    trState (∑ a ∈ s, A a) T = ∑ a ∈ s, trState (A a) T := by
  unfold trState
  rw [toLinearMap_sum, mul_sum, map_sum, Complex.re_sum]

section Stage
variable {ι : Type} {X : ι → Type} {H : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, FiniteDimensional ℂ (H i)]
  (S : StageOut ι X H)

def subProj (M : Finset ι) (x : ∀ i, X i) : ∀ i : M, X i.1 :=
  fun i => x i.1

def subFiber (M : Finset ι) (y : ∀ i : M, X i.1) : Finset (∀ i, X i) :=
  univ.filter (fun x => subProj M x = y)

def subProb (M : Finset ι) (y : ∀ i : M, X i.1) : ℝ :=
  ∑ x ∈ subFiber M y, S.P x

theorem subProb_nn (M : Finset ι) (y : ∀ i : M, X i.1) : 0 ≤ subProb S M y :=
  sum_nonneg fun x _ => S.nn x

theorem subProb_total (M : Finset ι) : ∑ y, subProb S M y = 1 := by
  unfold subProb subFiber
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
  exact S.total

def condOp (j : ι) (M : Finset ι) (y : ∀ i : M, X i.1) : H j →L[ℂ] H j :=
  (Complex.ofReal ((subProb S M y)⁻¹)) • ∑ x ∈ subFiber M y, (S.P x : ℂ) • S.B j x

theorem condOp_pos (j : ι) (M : Finset ι) (y : ∀ i : M, X i.1) :
    0 ≤ condOp S j M y :=
  smul_op_nonneg (inv_nonneg.mpr (subProb_nn S M y))
    (sum_nonneg fun x _ => smul_op_nonneg (S.nn x) (S.pos j x))

theorem condOp_trace (j : ι) (M : Finset ι) {y : ∀ i : M, X i.1}
    (_hy : 0 < subProb S M y) (T : H j →L[ℂ] H j) :
    trState (condOp S j M y) T =
      (subProb S M y)⁻¹ * ∑ x ∈ subFiber M y, S.P x * trState (S.B j x) T := by
  unfold condOp
  rw [trState_smul_real, trState_finset_sum]
  congr 1
  exact sum_congr rfl fun x _ => trState_smul_real (S.P x) (S.B j x) T

def cqEntropy (j : ι) (M : Finset ι) : ℝ :=
  shannon (subProb S M) + ∑ y, subProb S M y * vonNeumann (condOp S j M y) (condOp_pos S j M y)

def condSW (j : ι) (L : Finset ι) : ℝ :=
  cqEntropy S j univ - cqEntropy S j (univ \ L)

def SWFeasible (R : ι → ℝ) : Prop :=
  ∀ j : ι, ∀ L ⊆ univ.erase j, condSW S j L ≤ ∑ i ∈ L, R i

def univProjEquiv (X : ι → Type) : (∀ i, X i) ≃ (∀ i : (univ : Finset ι), X i.1) where
  toFun := subProj univ
  invFun y i := y ⟨i, mem_univ i⟩
  left_inv _ := rfl
  right_inv y := by funext ⟨i, _⟩; rfl

theorem subFiber_univ (x : ∀ i, X i) :
    subFiber univ (univProjEquiv X x) = {x} := by
  ext x'
  simp only [subFiber, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => (univProjEquiv X).injective h, fun h => by rw [h]; rfl⟩

theorem cqEntropy_univ (j : ι) :
    cqEntropy S j univ =
      shannon S.P + ∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x) := by
  unfold cqEntropy
  have hp (x) : subProb S univ (univProjEquiv X x) = S.P x := by
    unfold subProb
    rw [subFiber_univ, sum_singleton]
  have hs : shannon (subProb S univ) = shannon S.P := by
    unfold shannon
    rw [← (univProjEquiv X).sum_comp]
    exact sum_congr rfl fun x _ => by rw [hp]
  rw [hs]
  congr 1
  rw [← (univProjEquiv X).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [hp]
  rcases (S.nn x).eq_or_lt with h0 | hpos
  · simp [← h0]
  congr 2
  unfold condOp
  rw [hp, subFiber_univ, sum_singleton, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

theorem condSW_empty (j : ι) : condSW S j ∅ = 0 := by
  simp [condSW]

theorem cqEntropy_le_univ (j : ι) (M : Finset ι) :
    cqEntropy S j M ≤ cqEntropy S j univ := by
  rw [cqEntropy_univ]
  unfold cqEntropy shannon
  rw [← sum_add_distrib]
  have h1 : (∑ x, negMulLog (S.P x)) =
      ∑ y, ∑ x ∈ subFiber M y, negMulLog (S.P x) :=
    (sum_fiberwise_of_maps_to (g := subProj M) (fun _ _ => mem_univ _) _).symm
  have h2 : (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) =
      ∑ y, ∑ x ∈ subFiber M y, S.P x * vonNeumann (S.B j x) (S.pos j x) :=
    (sum_fiberwise_of_maps_to (g := subProj M) (fun _ _ => mem_univ _) _).symm
  rw [h1, h2, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rcases (subProb_nn S M y).eq_or_lt with h0 | hpos
  · have hx : ∀ x ∈ subFiber M y, S.P x = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ => S.nn x).mp h0.symm
    rw [← h0, negMulLog_zero, zero_mul, add_zero]
    rw [sum_eq_zero fun x hxm => by simp [hx x hxm],
      sum_eq_zero fun x hxm => by simp [hx x hxm], add_zero]
  let F := {x // x ∈ subFiber M y}
  let q : F → ℝ := fun x => S.P x.1 / subProb S M y
  have hq : ∀ x : F, 0 ≤ q x := fun x => div_nonneg (S.nn x.1) hpos.le
  have hq_sum : ∑ x : F, q x = 1 := by
    change (∑ x ∈ (subFiber M y).attach, S.P x.1 / subProb S M y) = 1
    rw [← sum_div, sum_attach _ S.P]
    exact div_self hpos.ne'
  have hpx (x : F) : S.P x.1 = subProb S M y * q x := by
    unfold q; rw [mul_div_cancel₀ _ hpos.ne']
  have hcl : (∑ x ∈ subFiber M y, negMulLog (S.P x)) =
      negMulLog (subProb S M y) + subProb S M y * shannon q := by
    rw [← sum_attach]
    have he (x : F) : negMulLog (S.P x.1) =
        q x * negMulLog (subProb S M y) + subProb S M y * negMulLog (q x) := by
      rw [hpx x, negMulLog_mul]
    simp_rw [he]
    rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    change (∑ x : F, q x) * negMulLog (subProb S M y) +
      subProb S M y * shannon q = _
    rw [hq_sum, one_mul]
  have hqm : ∀ T, trState (condOp S j M y) T =
      ∑ x : F, q x * trState (S.B j x.1) T := by
    intro T
    rw [condOp_trace S j M hpos T, ← sum_attach, mul_sum]
    exact sum_congr rfl fun x _ => by unfold q; ring
  have hhol := holevo_shannon q hq (fun x : F => S.B j x.1) (condOp S j M y)
    (fun x => S.pos j x.1) (fun x => S.trace1 j x.1) (condOp_pos S j M y) hqm
  have hmul := mul_le_mul_of_nonneg_left hhol hpos.le
  rw [mul_sub, mul_sum] at hmul
  have hqu : (∑ x : F, subProb S M y * (q x * vonNeumann (S.B j x.1) (S.pos j x.1))) =
      ∑ x ∈ subFiber M y, S.P x * vonNeumann (S.B j x) (S.pos j x) := by
    conv_rhs => rw [← sum_attach]
    exact sum_congr rfl fun x _ => by rw [← mul_assoc, ← hpx x]
  linarith [hmul, hqu, hcl]

theorem condSW_nonneg (j : ι) (L : Finset ι) : 0 ≤ condSW S j L :=
  sub_nonneg.mpr (cqEntropy_le_univ S j (univ \ L))

theorem sw_rate_nonneg (hr : 2 ≤ Fintype.card ι) {R : ι → ℝ}
    (hR : SWFeasible S R) (i : ι) : 0 ≤ R i := by
  have hne : (univ.erase i).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
  obtain ⟨j, hj⟩ := hne
  have hij : i ≠ j := (mem_erase.mp hj).1.symm
  have hsub : ({i} : Finset ι) ⊆ univ.erase j :=
    singleton_subset_iff.mpr (mem_erase.mpr ⟨hij, mem_univ i⟩)
  have h := (condSW_nonneg S j {i}).trans (hR j {i} hsub)
  simpa using h

def singleProb (j : ι) (u : X j) : ℝ :=
  ∑ x ∈ univ.filter (fun x => x j = u), S.P x

def singleOp (j : ι) (u : X j) : H j →L[ℂ] H j :=
  (Complex.ofReal ((singleProb S j u)⁻¹)) •
    ∑ x ∈ univ.filter (fun x => x j = u), (S.P x : ℂ) • S.B j x

theorem singleOp_pos (j : ι) (u : X j) : 0 ≤ singleOp S j u :=
  smul_op_nonneg (inv_nonneg.mpr (sum_nonneg fun x _ => S.nn x))
    (sum_nonneg fun x _ => smul_op_nonneg (S.nn x) (S.pos j x))

def singleProjEquiv (X : ι → Type) (j : ι) : X j ≃ (∀ i : ({j} : Finset ι), X i.1) where
  toFun u i := cast (congrArg X (mem_singleton.mp i.2).symm) u
  invFun y := y ⟨j, mem_singleton_self j⟩
  left_inv _ := rfl
  right_inv y := by
    funext ⟨i, hi⟩
    have e := mem_singleton.mp hi
    subst i
    rfl

theorem condSW_complement (j : ι) :
    condSW S j (univ.erase j) =
      shannon S.P + (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) -
        shannon (singleProb S j) -
          ∑ u, singleProb S j u * vonNeumann (singleOp S j u) (singleOp_pos S j u) := by
  unfold condSW
  have hsdiff : (univ : Finset ι) \ univ.erase j = {j} := by
    ext k
    simp
  rw [cqEntropy_univ, hsdiff]
  have hfib (u : X j) :
      subFiber {j} (singleProjEquiv X j u) = univ.filter (fun x => x j = u) := by
    ext x
    simp only [subFiber, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have hj := congrFun h ⟨j, mem_singleton_self j⟩
      simpa [subProj, singleProjEquiv] using hj
    · intro h
      funext ⟨i, hi⟩
      have e := mem_singleton.mp hi
      subst i
      simpa [subProj, singleProjEquiv] using h
  have hp (u : X j) : subProb S {j} (singleProjEquiv X j u) = singleProb S j u := by
    unfold subProb singleProb; rw [hfib]
  have hop (u : X j) : condOp S j {j} (singleProjEquiv X j u) = singleOp S j u := by
    unfold condOp singleOp; rw [hp, hfib]
  unfold cqEntropy
  have hs : shannon (subProb S {j}) = shannon (singleProb S j) := by
    unfold shannon
    rw [← (singleProjEquiv X j).sum_comp]
    exact sum_congr rfl fun u _ => by rw [hp]
  have hq : (∑ y, subProb S {j} y * vonNeumann (condOp S j {j} y) (condOp_pos S j {j} y)) =
      ∑ u, singleProb S j u * vonNeumann (singleOp S j u) (singleOp_pos S j u) := by
    rw [← (singleProjEquiv X j).sum_comp]
    exact sum_congr rfl fun u _ => by simp only [hp, hop]
  rw [hs, hq]
  ring

def avgOp (j : ι) : H j →L[ℂ] H j :=
  ∑ x, (S.P x : ℂ) • S.B j x

theorem avgOp_pos (j : ι) : 0 ≤ avgOp S j :=
  sum_nonneg fun x _ => smul_op_nonneg (S.nn x) (S.pos j x)

def senderInfo (j : ι) : ℝ :=
  vonNeumann (avgOp S j) (avgOp_pos S j) -
    ∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)

theorem condSW_of_not_mem {i : ι} (hsub : ∀ k, k ≠ i → Subsingleton (X k))
    (j : ι) {L : Finset ι} (hi : i ∉ L) : condSW S j L = 0 := by
  have him : i ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ i, hi⟩
  have hne : Nonempty (∀ k, X k) := by
    by_contra he
    rw [not_nonempty_iff] at he
    have := S.total
    simp at this
  obtain ⟨x₀⟩ := hne
  let e : (∀ k, X k) ≃ (∀ k : (univ \ L : Finset ι), X k.1) := {
    toFun := subProj (univ \ L)
    invFun := fun y k => if hk : k ∈ univ \ L then y ⟨k, hk⟩ else x₀ k
    left_inv := fun x => by
      funext k
      by_cases hk : k ∈ univ \ L
      · simp [hk, subProj]
      have hne' : k ≠ i := fun h => hk (h ▸ him)
      have := hsub k hne'
      exact Subsingleton.elim _ _
    right_inv := fun y => by funext ⟨k, hk⟩; simp [hk, subProj] }
  have hfib (x) : subFiber (univ \ L) (e x) = {x} := by
    ext x'
    simp only [subFiber, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => e.injective h, fun h => by rw [h]; rfl⟩
  have hp (x) : subProb S (univ \ L) (e x) = S.P x := by
    unfold subProb; rw [hfib, sum_singleton]
  have heq : cqEntropy S j (univ \ L) = cqEntropy S j univ := by
    rw [cqEntropy_univ]
    unfold cqEntropy
    have hs : shannon (subProb S (univ \ L)) = shannon S.P := by
      unfold shannon; rw [← e.sum_comp]; exact sum_congr rfl fun x _ => by rw [hp]
    rw [hs]
    congr 1
    rw [← e.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [hp]
    rcases (S.nn x).eq_or_lt with h0 | hpos
    · simp [← h0]
    congr 2
    unfold condOp
    rw [hp, hfib, sum_singleton, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  unfold condSW
  rw [heq, sub_self]

theorem condSW_of_mem {i : ι} (hsub : ∀ k, k ≠ i → Subsingleton (X k))
    (j : ι) {L : Finset ι} (hi : i ∈ L) :
    condSW S j L = shannon S.P - senderInfo S j := by
  have him : i ∉ univ \ L := fun h => (mem_sdiff.mp h).2 hi
  have hne : Nonempty (∀ k, X k) := by
    by_contra he
    rw [not_nonempty_iff] at he
    have := S.total
    simp at this
  obtain ⟨x₀⟩ := hne
  let y₀ : ∀ k : (univ \ L : Finset ι), X k.1 := fun k => x₀ k.1
  have huniq : ∀ y : (∀ k : (univ \ L : Finset ι), X k.1), y = y₀ := by
    intro y
    funext ⟨k, hk⟩
    have hne' : k ≠ i := fun h => him (h ▸ hk)
    have := hsub k hne'
    exact Subsingleton.elim _ _
  have hfib : subFiber (univ \ L) y₀ = univ := by
    ext x
    simp only [subFiber, mem_filter, mem_univ, true_and, iff_true]
    exact huniq _
  have hp : subProb S (univ \ L) y₀ = 1 := by
    unfold subProb; rw [hfib]; exact S.total
  have hop : condOp S j (univ \ L) y₀ = avgOp S j := by
    unfold condOp avgOp
    rw [hp, hfib, inv_one, Complex.ofReal_one, one_smul]
  have hcq : cqEntropy S j (univ \ L) = vonNeumann (avgOp S j) (avgOp_pos S j) := by
    unfold cqEntropy shannon
    rw [sum_eq_single y₀ (fun y _ hy => (hy (huniq y)).elim) (fun h => (h (mem_univ _)).elim),
      sum_eq_single y₀ (fun y _ hy => (hy (huniq y)).elim) (fun h => (h (mem_univ _)).elim)]
    simp [hp, hop]
  unfold condSW senderInfo
  rw [cqEntropy_univ, hcq]
  ring

theorem one_sender_upper {i : ι} (hsub : ∀ k, k ≠ i → Subsingleton (X k))
    {R : ι → ℝ} (hR : SWFeasible S R) {j : ι} (hj : j ≠ i) :
    shannon S.P - (∑ k, R k) ≤ senderInfo S j := by
  have hi : shannon S.P - senderInfo S j ≤ R i := by
    have h1 := hR j {i} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hj.symm, mem_univ i⟩))
    rwa [condSW_of_mem S hsub j (mem_singleton_self i), sum_singleton] at h1
  have hk (k : ι) (hk : k ∈ univ.erase i) : 0 ≤ R k := by
    have hne : k ≠ i := (mem_erase.mp hk).1
    have h1 := hR i {k} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne, mem_univ k⟩))
    rwa [condSW_of_not_mem S hsub i (by simp [hne.symm]), sum_singleton] at h1
  have hsum : R i ≤ ∑ k, R k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact le_add_of_nonneg_right (sum_nonneg hk)
  linarith

theorem one_sender_achievable {i : ι} (hr : 2 ≤ Fintype.card ι)
    (hsub : ∀ k, k ≠ i → Subsingleton (X k)) :
    have hne : (univ.erase i).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
    ∃ R : ι → ℝ, SWFeasible S R ∧
      shannon S.P - (∑ k, R k) = (univ.erase i).inf' hne (senderInfo S) := by
  intro hne
  let g₀ := (univ.erase i).inf' hne (senderInfo S)
  let R : ι → ℝ := fun k => if k = i then shannon S.P - g₀ else 0
  refine ⟨R, fun j L hL => ?_, ?_⟩
  · by_cases hi : i ∈ L
    · have hji : j ≠ i := fun h => (mem_erase.mp (hL hi)).1 h.symm
      have hg : g₀ ≤ senderInfo S j := inf'_le _ (mem_erase.mpr ⟨hji, mem_univ j⟩)
      rw [condSW_of_mem S hsub j hi]
      have hsum : (∑ k ∈ L, R k) = shannon S.P - g₀ := by
        rw [sum_eq_single i (fun k _ hk => by simp [R, hk]) (fun h => (h hi).elim)]
        simp [R]
      rw [hsum]
      linarith
    · rw [condSW_of_not_mem S hsub j hi,
        sum_eq_zero fun k hk => by
          have hki : k ≠ i := fun h => hi (h ▸ hk)
          simp [R, hki]]
  · have hsum : (∑ k, R k) = shannon S.P - g₀ := by simp [R]
    rw [hsum]
    ring

theorem one_sender_sw {i : ι} (hr : 2 ≤ Fintype.card ι)
    (hsub : ∀ k, k ≠ i → Subsingleton (X k)) :
    have hne : (univ.erase i).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
    IsGreatest {g | ∃ R, SWFeasible S R ∧ g = shannon S.P - ∑ k, R k}
      ((univ.erase i).inf' hne (senderInfo S)) := by
  intro hne
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hg⟩ := one_sender_achievable S hr hsub
    exact ⟨R, hR, hg.symm⟩
  · rintro g ⟨R, hR, rfl⟩
    exact Finset.le_inf' hne _ fun j hj => one_sender_upper S hsub hR (mem_erase.mp hj).1

end Stage
end
end S7
