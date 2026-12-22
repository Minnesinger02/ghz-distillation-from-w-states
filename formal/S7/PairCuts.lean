module

public import S7.OperatorFoundations

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section PairCutAndSamePairs

abbrev PairSite {r : ℕ} (i j : Fin r) :=
  Option {k : Fin r // k ≠ i ∧ k ≠ j}

def PairAlpha {r : ℕ} (D : Fin r → Type) (i j : Fin r) : PairSite i j → Type
  | none => D i × D j
  | some k => D k.1

instance pairAlphaFintype {r : ℕ} (D : Fin r → Type) [∀ k, Fintype (D k)]
    (i j : Fin r) (u : PairSite i j) : Fintype (PairAlpha D i j u) := by
  cases u <;> dsimp [PairAlpha] <;> infer_instance

instance pairAlphaDecEq {r : ℕ} (D : Fin r → Type) [∀ k, DecidableEq (D k)]
    (i j : Fin r) (u : PairSite i j) : DecidableEq (PairAlpha D i j u) := by
  cases u <;> dsimp [PairAlpha] <;> infer_instance

def pairSplitEquiv {r : ℕ} (D : Fin r → Type) {i j : Fin r} (hij : i ≠ j) :
    (∀ k : Fin r, D k) ≃ (∀ u : PairSite i j, PairAlpha D i j u) where
  toFun d u :=
    match u with
    | none => (d i, d j)
    | some k => d k.1
  invFun g k :=
    if hki : k = i then cast (congrArg D hki.symm) (g none).1
    else if hkj : k = j then cast (congrArg D hkj.symm) (g none).2
    else g (some ⟨k, hki, hkj⟩)
  left_inv d := by
    funext k
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  right_inv g := by
    funext u
    cases u with
    | none =>
      dsimp only [PairAlpha]
      refine Prod.ext ?_ ?_
      · simp
      · simp [hij.symm]
    | some k =>
      rcases k with ⟨k, hk1, hk2⟩
      dsimp only [PairAlpha]
      simp [hk1, hk2]
      rfl

def pairSpaceIso {r : ℕ} (D : Fin r → Type) [∀ k, Fintype (D k)]
    {i j : Fin r} (hij : i ≠ j) :
    PartySpace (Fin r) D ≃ₗᵢ[ℂ] PartySpace (PairSite i j) (PairAlpha D i j) :=
  regEquiv (pairSplitEquiv D hij)

def tensor2Op {A₁ A₂ B₁ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype B₁] [Fintype B₂]
    (L₁ : Register A₁ →L[ℂ] Register B₁) (L₂ : Register A₂ →L[ℂ] Register B₂) :
    Register (A₁ × A₂) →L[ℂ] Register (B₁ × B₂) :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun d : B₁ × B₂ =>
      ∑ a : A₁ × A₂, x a *
        (L₁ (EuclideanSpace.single a.1 1) d.1 * L₂ (EuclideanSpace.single a.2 1) d.2)
    map_add' x y := by
      ext d
      change (∑ a : A₁ × A₂, (x a + y a) * _) =
        (∑ a : A₁ × A₂, x a * _) + (∑ a : A₁ × A₂, y a * _)
      simp_rw [add_mul, sum_add_distrib]
    map_smul' c x := by
      ext d
      change (∑ a : A₁ × A₂, (c * x a) * _) = c * ∑ a : A₁ × A₂, x a * _
      rw [mul_sum]
      refine sum_congr rfl fun a _ => by ring }

theorem tensor2Op_apply_basis {A₁ A₂ B₁ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype B₁] [Fintype B₂]
    (L₁ : Register A₁ →L[ℂ] Register B₁) (L₂ : Register A₂ →L[ℂ] Register B₂)
    (a : A₁ × A₂) (d : B₁ × B₂) :
    tensor2Op L₁ L₂ (EuclideanSpace.single a 1) d =
      L₁ (EuclideanSpace.single a.1 1) d.1 * L₂ (EuclideanSpace.single a.2 1) d.2 := by
  change (∑ b : A₁ × A₂, (EuclideanSpace.single a (1 : ℂ) : Register (A₁ × A₂)) b *
    (L₁ (EuclideanSpace.single b.1 1) d.1 * L₂ (EuclideanSpace.single b.2 1) d.2)) = _
  rw [sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem tensor2Op_iso {A₁ A₂ B₁ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype B₁] [Fintype B₂]
    (L₁ : Register A₁ →L[ℂ] Register B₁) (L₂ : Register A₂ →L[ℂ] Register B₂)
    (h1 : (adjoint L₁).comp L₁ = 1) (h2 : (adjoint L₂).comp L₂ = 1) :
    (adjoint (tensor2Op L₁ L₂)).comp (tensor2Op L₁ L₂) = 1 := by
  apply isometry_adjoint_comp
  intro x
  have h1_in (a₁ b₁ : A₁) :
      ⟪L₁ (EuclideanSpace.single a₁ 1), L₁ (EuclideanSpace.single b₁ 1)⟫_ℂ =
        if a₁ = b₁ then 1 else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint L₁).comp L₁) (EuclideanSpace.single a₁ 1), EuclideanSpace.single b₁ 1⟫_ℂ = _
    rw [h1, one_apply_eq_self, EuclideanSpace.inner_single_left]
    by_cases h : a₁ = b₁
    · subst h; simp
    · simp [h]
  have h2_in (a₂ b₂ : A₂) :
      ⟪L₂ (EuclideanSpace.single a₂ 1), L₂ (EuclideanSpace.single b₂ 1)⟫_ℂ =
        if a₂ = b₂ then 1 else 0 := by
    rw [← adjoint_inner_left]
    change ⟪((adjoint L₂).comp L₂) (EuclideanSpace.single a₂ 1), EuclideanSpace.single b₂ 1⟫_ℂ = _
    rw [h2, one_apply_eq_self, EuclideanSpace.inner_single_left]
    by_cases h : a₂ = b₂
    · subst h; simp
    · simp [h]
  have hinner : ⟪tensor2Op L₁ L₂ x, tensor2Op L₁ L₂ x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hexp (d₁ : B₁) (d₂ : B₂) :
        ⟪tensor2Op L₁ L₂ x (d₁, d₂), tensor2Op L₁ L₂ x (d₁, d₂)⟫_ℂ =
          ∑ a : A₁ × A₂, ∑ b : A₁ × A₂,
            (conj (x a) * x b) *
              (conj (L₁ (EuclideanSpace.single a.1 1) d₁) * L₁ (EuclideanSpace.single b.1 1) d₁) *
              (conj (L₂ (EuclideanSpace.single a.2 1) d₂) * L₂ (EuclideanSpace.single b.2 1) d₂) := by
      change (∑ b : A₁ × A₂, x b *
          (L₁ (EuclideanSpace.single b.1 1) d₁ * L₂ (EuclideanSpace.single b.2 1) d₂)) *
        conj (∑ a : A₁ × A₂, x a *
          (L₁ (EuclideanSpace.single a.1 1) d₁ * L₂ (EuclideanSpace.single a.2 1) d₂)) = _
      rw [map_sum, Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      simp only [map_mul]
      ring
    simp_rw [hexp]
    have hswap :
        (∑ d₁ : B₁, ∑ d₂ : B₂, ∑ a : A₁ × A₂, ∑ b : A₁ × A₂,
          (conj (x a) * x b) *
            (conj (L₁ (EuclideanSpace.single a.1 1) d₁) * L₁ (EuclideanSpace.single b.1 1) d₁) *
            (conj (L₂ (EuclideanSpace.single a.2 1) d₂) * L₂ (EuclideanSpace.single b.2 1) d₂)) =
        ∑ a : A₁ × A₂, ∑ b : A₁ × A₂,
          (conj (x a) * x b) *
            ⟪L₁ (EuclideanSpace.single a.1 1), L₁ (EuclideanSpace.single b.1 1)⟫_ℂ *
            ⟪L₂ (EuclideanSpace.single a.2 1), L₂ (EuclideanSpace.single b.2 1)⟫_ℂ := by
      trans (∑ d₁ : B₁, ∑ a : A₁ × A₂, ∑ b : A₁ × A₂,
          (conj (x a) * x b) *
            (conj (L₁ (EuclideanSpace.single a.1 1) d₁) * L₁ (EuclideanSpace.single b.1 1) d₁) *
            ⟪L₂ (EuclideanSpace.single a.2 1), L₂ (EuclideanSpace.single b.2 1)⟫_ℂ)
      · refine sum_congr rfl fun d₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum, PiLp.inner_apply]
        congr 1
        refine sum_congr rfl fun d₂ _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      · rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        trans (∑ d₁ : B₁,
            ((conj (x a) * x b) *
              ⟪L₂ (EuclideanSpace.single a.2 1), L₂ (EuclideanSpace.single b.2 1)⟫_ℂ) *
            (conj (L₁ (EuclideanSpace.single a.1 1) d₁) *
              L₁ (EuclideanSpace.single b.1 1) d₁))
        · refine sum_congr rfl fun d₁ _ => by ring
        · rw [← mul_sum]
          have h1s : (∑ d₁ : B₁, conj (L₁ (EuclideanSpace.single a.1 1) d₁) *
              L₁ (EuclideanSpace.single b.1 1) d₁) =
              ∑ d₁ : B₁, ⟪L₁ (EuclideanSpace.single a.1 1) d₁,
                L₁ (EuclideanSpace.single b.1 1) d₁⟫_ℂ :=
            sum_congr rfl fun d₁ _ => by simp [RCLike.inner_apply, mul_comm]
          rw [h1s, ← PiLp.inner_apply]
          ring
    rw [hswap, PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    simp_rw [h1_in, h2_in]
    rw [sum_eq_single a]
    · simp only [↓reduceIte, mul_one]; rw [RCLike.inner_apply, mul_comm]
    · intro b _ hb
      rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
      by_cases h1e : a₁ = b₁
      · have h2e : a₂ ≠ b₂ := fun h => hb (Prod.ext h1e.symm h.symm)
        simp [h2e]
      · simp [h1e]
    · simp
  have hre := congrArg RCLike.re hinner
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

def pairLocalOp {r : ℕ} {α D : Fin r → Type}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] [∀ k, Fintype (D k)]
    {i j : Fin r} (_hij : i ≠ j)
    (L : ∀ k, Register (α k) →L[ℂ] Register (D k)) :
    ∀ u : PairSite i j, Register (PairAlpha α i j u) →L[ℂ] Register (PairAlpha D i j u)
  | none => tensor2Op (L i) (L j)
  | some k => L k.1

theorem pairSpaceIso_piTensorOp {r : ℕ} {α D : Fin r → Type}
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] [∀ k, Fintype (D k)]
    {i j : Fin r} (hij : i ≠ j)
    (L : ∀ k, Register (α k) →L[ℂ] Register (D k)) (ξ : PartySpace (Fin r) α) :
    pairSpaceIso D hij (piTensorOp L ξ) =
      piTensorOp (pairLocalOp hij L) (pairSpaceIso α hij ξ) := by
  ext dg
  change (∑ a : ∀ k, α k, ξ a *
      ∏ k : Fin r, L k (EuclideanSpace.single (a k) 1) ((pairSplitEquiv D hij).symm dg k)) =
    ∑ ag : (∀ u : PairSite i j, PairAlpha α i j u),
      ξ ((pairSplitEquiv α hij).symm ag) *
        ∏ u : PairSite i j,
          pairLocalOp hij L u (EuclideanSpace.single (ag u) 1) (dg u)
  rw [← (pairSplitEquiv α hij).symm.sum_comp]
  refine sum_congr rfl fun ag _ => ?_
  congr 1
  rw [Fintype.prod_option]
  dsimp only [pairLocalOp]
  change (∏ k : Fin r, L k (EuclideanSpace.single ((pairSplitEquiv α hij).symm ag k) 1)
      ((pairSplitEquiv D hij).symm dg k)) =
    tensor2Op (L i) (L j) (EuclideanSpace.single (ag none) 1) (dg none) *
      ∏ k : {k : Fin r // k ≠ i ∧ k ≠ j},
        L k.1 (EuclideanSpace.single (ag (some k)) 1) (dg (some k))
  erw [tensor2Op_apply_basis (L i) (L j) (ag none) (dg none)]
  let a := (pairSplitEquiv α hij).symm ag
  let d := (pairSplitEquiv D hij).symm dg
  have hai : a i = (ag none).1 :=
    congrArg Prod.fst (congrFun ((pairSplitEquiv α hij).apply_symm_apply ag) none)
  have haj : a j = (ag none).2 :=
    congrArg Prod.snd (congrFun ((pairSplitEquiv α hij).apply_symm_apply ag) none)
  have hdi : d i = (dg none).1 :=
    congrArg Prod.fst (congrFun ((pairSplitEquiv D hij).apply_symm_apply dg) none)
  have hdj : d j = (dg none).2 :=
    congrArg Prod.snd (congrFun ((pairSplitEquiv D hij).apply_symm_apply dg) none)
  have hak (k : {k : Fin r // k ≠ i ∧ k ≠ j}) : a k.1 = ag (some k) :=
    congrFun ((pairSplitEquiv α hij).apply_symm_apply ag) (some k)
  have hdk (k : {k : Fin r // k ≠ i ∧ k ≠ j}) : d k.1 = dg (some k) :=
    congrFun ((pairSplitEquiv D hij).apply_symm_apply dg) (some k)
  change (∏ k : Fin r, L k (EuclideanSpace.single (a k) 1) (d k)) = _
  rw [← mul_prod_erase univ (fun k => L k (EuclideanSpace.single (a k) 1) (d k)) (mem_univ i),
    ← mul_prod_erase (univ.erase i) (fun k => L k (EuclideanSpace.single (a k) 1) (d k))
      (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  rw [hai, haj, hdi, hdj, ← mul_assoc]
  congr 1
  have hsub : ((univ.erase i).erase j) =
      (univ : Finset {k : Fin r // k ≠ i ∧ k ≠ j}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext k
    simp [and_comm]
  rw [hsub, prod_map]
  refine prod_congr rfl fun k _ => ?_
  dsimp only [Function.Embedding.coeFn_mk]
  rw [hak k, hdk k]

def collapsePhaseState {r : ℕ} (s : PhaseState (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    PhaseState (PairSite i j) where
  a u := match u with | none => s.a i + s.a j | some k => s.a k.1
  z := s.z
  valid := by
    have hsum : (∑ u : PairSite i j,
        (match u with | none => s.a i + s.a j | some k => s.a k.1)) =
        ∑ k : Fin r, s.a k := by
      rw [Fintype.sum_option,
        ← add_sum_erase univ s.a (mem_univ i),
        ← add_sum_erase (univ.erase i) s.a (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        ← add_assoc]
      congr 1
      have hsub : ((univ.erase i).erase j) =
          (univ : Finset {k : Fin r // k ≠ i ∧ k ≠ j}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext k; simp [and_comm]
      rw [hsub, sum_map]
      rfl
    refine ⟨fun u _ => ?_, hsum.trans_le s.valid.norm⟩
    cases u with
    | none => exact add_nonneg (s.valid.nn i (mem_univ i)) (s.valid.nn j (mem_univ j))
    | some k => exact s.valid.nn k.1 (mem_univ k.1)
  norm := by
    have hsum : (∑ u : PairSite i j,
        (match u with | none => s.a i + s.a j | some k => s.a k.1)) =
        ∑ k : Fin r, s.a k := by
      rw [Fintype.sum_option,
        ← add_sum_erase univ s.a (mem_univ i),
        ← add_sum_erase (univ.erase i) s.a (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        ← add_assoc]
      congr 1
      have hsub : ((univ.erase i).erase j) =
          (univ : Finset {k : Fin r // k ≠ i ∧ k ≠ j}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext k; simp [and_comm]
      rw [hsub, sum_map]
      rfl
    rw [hsum]
    exact s.norm

def embedPairQubitOp (ai aj : ℝ) : Qubit →L[ℂ] Register (Bit × Bit) :=
  let v₀ : Register (Bit × Bit) := EuclideanSpace.single (0, 0) 1
  let v₁ : Register (Bit × Bit) :=
    if ai + aj = 0 then EuclideanSpace.single (1, 0) 1
    else (↑(√(ai / (ai + aj))) : ℂ) • EuclideanSpace.single (1, 0) 1 +
      (↑(√(aj / (ai + aj))) : ℂ) • EuclideanSpace.single (0, 1) 1
  LinearMap.toContinuousLinearMap {
    toFun x := (x 0) • v₀ + (x 1) • v₁
    map_add' x y := by simp [add_smul]; abel
    map_smul' c x := by simp [mul_smul, smul_add] }

theorem embedPairQubitOp_iso {ai aj : ℝ} (hai : 0 ≤ ai) (haj : 0 ≤ aj) :
    (adjoint (embedPairQubitOp ai aj)).comp (embedPairQubitOp ai aj) = 1 := by
  apply isometry_adjoint_comp
  intro x
  let v₀ : Register (Bit × Bit) := EuclideanSpace.single (0, 0) 1
  let v₁ : Register (Bit × Bit) :=
    if ai + aj = 0 then EuclideanSpace.single (1, 0) 1
    else (↑(√(ai / (ai + aj))) : ℂ) • EuclideanSpace.single (1, 0) 1 +
      (↑(√(aj / (ai + aj))) : ℂ) • EuclideanSpace.single (0, 1) 1
  have hv0 : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [v₀]
  have hv01 : ⟪v₀, v₁⟫_ℂ = 0 := by
    dsimp only [v₀, v₁]
    split
    · rw [EuclideanSpace.inner_single_left]; simp
    · rw [inner_add_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp
  have hv10 : ⟪v₁, v₀⟫_ℂ = 0 := by
    rw [← conj_inner_symm, hv01, map_zero]
  have hv1 : ⟪v₁, v₁⟫_ℂ = 1 := by
    dsimp only [v₁]
    by_cases h0 : ai + aj = 0
    · rw [ite_eq_left h0, EuclideanSpace.inner_single_left]; simp
    · have hpos : 0 < ai + aj := (add_nonneg hai haj).lt_of_ne' h0
      rw [ite_eq_right h0]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left, Complex.conj_ofReal]
      have h10_10 : (EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ)) (1, 0) = 1 := by simp
      have h01_10 : (EuclideanSpace.single ((0 : Bit), (1 : Bit)) (1 : ℂ)) (1, 0) = 0 := by simp
      have h10_01 : (EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ)) (0, 1) = 0 := by simp
      have h01_01 : (EuclideanSpace.single ((0 : Bit), (1 : Bit)) (1 : ℂ)) (0, 1) = 1 := by simp
      rw [h10_10, h01_10, h10_01, h01_01]
      simp only [map_one, mul_one, mul_zero, add_zero, zero_add, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg hai hpos.le),
        Real.mul_self_sqrt (div_nonneg haj hpos.le), ← Complex.ofReal_add]
      rw [← add_div, div_self hpos.ne', Complex.ofReal_one]
  have hexp : ⟪embedPairQubitOp ai aj x, embedPairQubitOp ai aj x⟫_ℂ = ⟪x, x⟫_ℂ := by
    change ⟪(x 0) • v₀ + (x 1) • v₁, (x 0) • v₀ + (x 1) • v₁⟫_ℂ = ⟪x, x⟫_ℂ
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hv0, hv01, hv10, hv1, mul_one, mul_zero, add_zero, zero_add]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply]
  have hre := congrArg RCLike.re hexp
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using hre

def pairEmbedOp {r : ℕ} (a : Fin r → ℝ) {i j : Fin r} :
    ∀ u : PairSite i j, Qubit →L[ℂ] Register (PairAlpha (fun _ => Bit) i j u)
  | none => embedPairQubitOp (a i) (a j)
  | some _ => (1 : Qubit →L[ℂ] Qubit)

theorem pairSpaceIso_phaseKet {r : ℕ} (s : PhaseState (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    pairSpaceIso (fun _ => Bit) hij (phaseKet s) =
      piTensorOp (pairEmbedOp s.a (i := i) (j := j))
        (phaseKet (collapsePhaseState s hij)) := by
  have hai : 0 ≤ s.a i := s.valid.nn i (mem_univ i)
  have haj : 0 ≤ s.a j := s.valid.nn j (mem_univ j)
  ext dg
  let d : Fin r → Bit := (pairSplitEquiv (fun _ => Bit) hij).symm dg
  change phaseKet s d =
    ∑ b : (PairSite i j → Bit),
      phaseKet (collapsePhaseState s hij) b *
        ∏ u : PairSite i j,
          pairEmbedOp s.a (i := i) (j := j) u (EuclideanSpace.single (b u) 1) (dg u)
  have hdi : d i = (dg none).1 :=
    congrArg Prod.fst (congrFun ((pairSplitEquiv (fun _ => Bit) hij).apply_symm_apply dg) none)
  have hdj : d j = (dg none).2 :=
    congrArg Prod.snd (congrFun ((pairSplitEquiv (fun _ => Bit) hij).apply_symm_apply dg) none)
  have hdk (k : {k : Fin r // k ≠ i ∧ k ≠ j}) : d k.1 = dg (some k) :=
    congrFun ((pairSplitEquiv (fun _ => Bit) hij).apply_symm_apply dg) (some k)
  let b_of (b0 : Bit) : PairSite i j → Bit :=
    fun u => match u with | none => b0 | some k => dg (some k)
  have hrest_zero (b : PairSite i j → Bit)
      (hne : ∃ k : {k : Fin r // k ≠ i ∧ k ≠ j}, b (some k) ≠ dg (some k)) :
      (∏ u : PairSite i j,
        pairEmbedOp s.a (i := i) (j := j) u (EuclideanSpace.single (b u) 1) (dg u)) = 0 := by
    obtain ⟨k₀, hk₀⟩ := hne
    refine prod_eq_zero (mem_univ (some k₀)) ?_
    change (EuclideanSpace.single (b (some k₀)) (1 : ℂ) : Qubit) (dg (some k₀)) = 0
    have h (a v : Bit) (hn : a ≠ v) : (EuclideanSpace.single a (1 : ℂ) : Qubit) v = 0 := by simp [hn.symm]
    exact h _ _ hk₀
  have hsum_two :
      (∑ b : (PairSite i j → Bit),
        phaseKet (collapsePhaseState s hij) b *
          ∏ u : PairSite i j,
            pairEmbedOp s.a (i := i) (j := j) u (EuclideanSpace.single (b u) 1) (dg u)) =
      ∑ b0 : Bit,
        phaseKet (collapsePhaseState s hij) (b_of b0) *
          embedPairQubitOp (s.a i) (s.a j) (EuclideanSpace.single b0 1) (dg none) := by
    have hbij : b_of 0 ≠ b_of 1 := fun h => by
      have := congrFun h none; simp [b_of] at this
    trans (∑ b ∈ ({b_of 0,b_of 1} : Finset (PairSite i j → Bit)),
      phaseKet (collapsePhaseState s hij) b * ∏ u : PairSite i j,
        pairEmbedOp s.a (i := i) (j := j) u (EuclideanSpace.single (b u) 1) (dg u))
    rotate_left
    ·
      rw [sum_pair hbij, Fin.sum_univ_two]
      have hp (v : Bit) :
          (∏ u : PairSite i j, pairEmbedOp s.a (i := i) (j := j) u
            (EuclideanSpace.single (b_of v u) 1) (dg u)) =
            embedPairQubitOp (s.a i) (s.a j) (EuclideanSpace.single v 1) (dg none) := by
        rw [Fintype.prod_option]
        have hrest (k : {k : Fin r // k ≠ i ∧ k ≠ j}) :
            pairEmbedOp s.a (i := i) (j := j) (some k)
              (EuclideanSpace.single (b_of v (some k)) 1) (dg (some k)) = 1 := by
          change (EuclideanSpace.single (dg (some k)) (1 : ℂ) : Qubit) (dg (some k)) = 1
          have h (a : Bit) : (EuclideanSpace.single a (1 : ℂ) : Qubit) a = 1 := by simp
          exact h _
        rw [prod_eq_one (fun k _ => hrest k), mul_one]
        rfl
      rw [hp,hp]
    symm
    refine sum_subset (subset_univ _) fun b _ hnb => ?_
    simp only [mem_insert, mem_singleton, not_or] at hnb
    have hne : ∃ k : {k : Fin r // k ≠ i ∧ k ≠ j}, b (some k) ≠ dg (some k) := by
      by_contra hall
      push Not at hall
      rcases (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) (b none) with hb0 | hb1
      · apply hnb.1
        funext u; cases u with | none => exact hb0 | some k => exact hall k
      · apply hnb.2
        funext u; cases u with | none => exact hb1 | some k => exact hall k
    rw [hrest_zero b hne, mul_zero]
  rw [hsum_two, Fin.sum_univ_two]
  have hemb0 : embedPairQubitOp (s.a i) (s.a j) (EuclideanSpace.single 0 1) =
      EuclideanSpace.single (0, 0) 1 := by
    ext p; simp [embedPairQubitOp]
  have hemb1 : embedPairQubitOp (s.a i) (s.a j) (EuclideanSpace.single 1 1) =
      if s.a i + s.a j = 0 then EuclideanSpace.single (1, 0) 1
      else (↑(√(s.a i / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (1, 0) 1 +
        (↑(√(s.a j / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (0, 1) 1 := by
    ext p; simp [embedPairQubitOp]
  rw [hemb0, hemb1]
  rcases hpair : dg none with ⟨bi, bj⟩
  fin_cases bi <;> fin_cases bj
  · -- (0, 0) at (i, j)
    have h10 : (if s.a i + s.a j = 0 then (EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ))
        else (↑(√(s.a i / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (1, 0) 1 +
          (↑(√(s.a j / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (0, 1) 1) (0, 0) = 0 := by
      split <;> simp
    have h00 : (EuclideanSpace.single ((0 : Bit), (0 : Bit)) (1 : ℂ)) (0, 0) = 1 := by simp
    erw [h10, h00, mul_zero, add_zero, mul_one]
    by_cases hdz : d = 0
    · have hbz : b_of 0 = 0 := by
        funext u
        cases u with
        | none => rfl
        | some k =>
          have := congrFun hdz k.1
          simpa [b_of, ← hdk k] using this
      rw [hdz, hbz]
      simp [phaseKet, w_vac, collapsePhaseState]
    · by_cases hdexc : ∃ m : Fin r, d = excited m
      · obtain ⟨m, hm⟩ := hdexc
        have hmi : m ≠ i := fun h => by
          subst h
          have := congrFun hm m
          rw [hdi, hpair] at this
          simp [excited] at this
        have hmj : m ≠ j := fun h => by
          subst h
          have := congrFun hm m
          rw [hdj, hpair] at this
          simp [excited] at this
        let mk : {k : Fin r // k ≠ i ∧ k ≠ j} := ⟨m, hmi, hmj⟩
        have hbexc : b_of 0 = excited (some mk) := by
          funext u
          cases u with
          | none => simp [b_of, excited]
          | some k =>
            dsimp only [b_of]
            rw [← hdk k, hm]
            by_cases hkm : k = mk
            · subst hkm; simp [excited, mk]
            · have hval : k.1 ≠ m := fun hv => hkm (Subtype.ext hv)
              simp [excited, Pi.single_eq_of_ne hval, hkm]
        rw [hm, hbexc]
        simp [phaseKet, w_exc, collapsePhaseState, mk]
      · have hbnz : b_of 0 ≠ 0 := fun h => hdz (by
          funext m
          by_cases hmi : m = i
          · subst hmi; rw [hdi, hpair]; rfl
          · by_cases hmj : m = j
            · subst hmj; rw [hdj, hpair]; rfl
            · have := congrFun h (some ⟨m, hmi, hmj⟩)
              simpa [b_of, ← hdk ⟨m, hmi, hmj⟩] using this)
        have hbnexc : ¬ ∃ u : PairSite i j, b_of 0 = excited u := by
          rintro ⟨u, hu⟩
          cases u with
          | none =>
            have := congrFun hu none
            simp [b_of, excited] at this
          | some k =>
            apply hdexc
            refine ⟨k.1, funext fun m => ?_⟩
            by_cases hmi : m = i
            · subst hmi
              rw [hdi, hpair]
              simp [excited, Pi.single_eq_of_ne k.2.1.symm]
            · by_cases hmj : m = j
              · subst hmj
                rw [hdj, hpair]
                simp [excited, Pi.single_eq_of_ne k.2.2.symm]
              · have := congrFun hu (some ⟨m, hmi, hmj⟩)
                dsimp only [b_of] at this
                rw [hdk ⟨m, hmi, hmj⟩, this]
                by_cases hmk : (⟨m, hmi, hmj⟩ : {k : Fin r // k ≠ i ∧ k ≠ j}) = k
                · have hv : m = k.1 := congrArg Subtype.val hmk
                  subst hv; simp [excited]
                · have hv : m ≠ k.1 := fun he => hmk (Subtype.ext he)
                  simp [excited, hmk, hv]
        push Not at hdexc hbnexc
        simp [phaseKet, wKet, hdz, hdexc, hbnz, hbnexc]
  · -- (0, 1) at (i, j)
    have h00 : (EuclideanSpace.single ((0 : Bit), (0 : Bit)) (1 : ℂ)) (0, 1) = 0 := by simp
    erw [h00, mul_zero, zero_add]
    by_cases hall0 : ∀ k : {k : Fin r // k ≠ i ∧ k ≠ j}, (dg (some k) : Bit) = (0 : Bit)
    · have hd_eq : d = excited j := by
        funext m
        by_cases hmi : m = i
        · subst hmi; rw [hdi, hpair]; simp [excited, Pi.single_eq_of_ne hij]
        · by_cases hmj : m = j
          · subst hmj; rw [hdj, hpair]; simp [excited]
          · rw [hdk ⟨m, hmi, hmj⟩, hall0 ⟨m, hmi, hmj⟩]
            simp [excited, Pi.single_eq_of_ne hmj]
      have hb_eq : b_of 1 = excited none := by
        funext u
        cases u with
        | none => simp [b_of, excited]
        | some k => simp [b_of, hall0 k, excited]
      rw [hd_eq, hb_eq]
      simp only [phaseKet, w_exc, collapsePhaseState]
      by_cases hsum0 : s.a i + s.a j = 0
      · have hj0 : s.a j = 0 := by linarith
        rw [ite_eq_left hsum0, hj0]
        simp
      · have hpos : 0 < s.a i + s.a j := (add_nonneg hai haj).lt_of_ne' hsum0
        rw [ite_eq_right hsum0]
        have hev : ((↑(√(s.a i / (s.a i + s.a j))) : ℂ) •
            EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ) +
            (↑(√(s.a j / (s.a i + s.a j))) : ℂ) •
            EuclideanSpace.single ((0 : Bit), (1 : Bit)) (1 : ℂ)) (0, 1) =
            (↑(√(s.a j / (s.a i + s.a j))) : ℂ) := by
          simp
        erw [hev, ← Complex.ofReal_mul, ← Real.sqrt_mul (add_nonneg hai haj),
          mul_div_cancel₀ _ hpos.ne']
    · push Not at hall0
      obtain ⟨k₀, hk₀⟩ := hall0
      have hdnz : d ≠ 0 := fun h => by
        have := congrFun h j; rw [hdj, hpair] at this; simp at this
      have hdnexc : ¬ ∃ m : Fin r, d = excited m := by
        rintro ⟨m, hm⟩
        by_cases hmj : m = j
        · subst hmj
          have := congrFun hm k₀.1
          rw [hdk k₀, excited, Pi.single_eq_of_ne k₀.2.2] at this
          exact hk₀ this
        · have := congrFun hm j
          rw [hdj, hpair, excited, Pi.single_eq_of_ne (Ne.symm hmj)] at this
          simp at this
      have hbnz : b_of 1 ≠ 0 := fun h => by
        have := congrFun h none; simp [b_of] at this
      have hbnexc : ¬ ∃ u : PairSite i j, b_of 1 = excited u := by
        rintro ⟨u, hu⟩
        cases u with
        | none =>
          have := congrFun hu (some k₀)
          simp [b_of, excited] at this
          exact hk₀ this
        | some k =>
          have := congrFun hu none
          simp [b_of, excited] at this
      push Not at hdnexc hbnexc
      simp [phaseKet, wKet, hdnz, hdnexc, hbnz, hbnexc]
  · -- (1, 0) at (i, j)
    have h00 : (EuclideanSpace.single ((0 : Bit), (0 : Bit)) (1 : ℂ)) (1, 0) = 0 := by simp
    erw [h00, mul_zero, zero_add]
    by_cases hall0 : ∀ k : {k : Fin r // k ≠ i ∧ k ≠ j}, (dg (some k) : Bit) = (0 : Bit)
    · have hd_eq : d = excited i := by
        funext m
        by_cases hmi : m = i
        · subst hmi; rw [hdi, hpair]; simp [excited]
        · by_cases hmj : m = j
          · subst hmj; rw [hdj, hpair]; simp [excited, Pi.single_eq_of_ne hij.symm]
          · rw [hdk ⟨m, hmi, hmj⟩, hall0 ⟨m, hmi, hmj⟩]
            simp [excited, Pi.single_eq_of_ne hmi]
      have hb_eq : b_of 1 = excited none := by
        funext u
        cases u with
        | none => simp [b_of, excited]
        | some k => simp [b_of, hall0 k, excited]
      rw [hd_eq, hb_eq]
      simp only [phaseKet, w_exc, collapsePhaseState]
      by_cases hsum0 : s.a i + s.a j = 0
      · have hi0 : s.a i = 0 := by linarith
        rw [ite_eq_left hsum0, hsum0, hi0]
        simp
      · have hpos : 0 < s.a i + s.a j := (add_nonneg hai haj).lt_of_ne' hsum0
        rw [ite_eq_right hsum0]
        have hev : ((↑(√(s.a i / (s.a i + s.a j))) : ℂ) •
            EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ) +
            (↑(√(s.a j / (s.a i + s.a j))) : ℂ) •
            EuclideanSpace.single ((0 : Bit), (1 : Bit)) (1 : ℂ)) (1, 0) =
            (↑(√(s.a i / (s.a i + s.a j))) : ℂ) := by
          simp
        erw [hev, ← Complex.ofReal_mul, ← Real.sqrt_mul (add_nonneg hai haj),
          mul_div_cancel₀ _ hpos.ne']
    · push Not at hall0
      obtain ⟨k₀, hk₀⟩ := hall0
      have hdnz : d ≠ 0 := fun h => by
        have := congrFun h i; rw [hdi, hpair] at this; simp at this
      have hdnexc : ¬ ∃ m : Fin r, d = excited m := by
        rintro ⟨m, hm⟩
        by_cases hmi : m = i
        · subst hmi
          have := congrFun hm k₀.1
          rw [hdk k₀, excited, Pi.single_eq_of_ne k₀.2.1] at this
          exact hk₀ this
        · have := congrFun hm i
          rw [hdi, hpair, excited, Pi.single_eq_of_ne (Ne.symm hmi)] at this
          simp at this
      have hbnz : b_of 1 ≠ 0 := fun h => by
        have := congrFun h none; simp [b_of] at this
      have hbnexc : ¬ ∃ u : PairSite i j, b_of 1 = excited u := by
        rintro ⟨u, hu⟩
        cases u with
        | none =>
          have := congrFun hu (some k₀)
          simp [b_of, excited] at this
          exact hk₀ this
        | some k =>
          have := congrFun hu none
          simp [b_of, excited] at this
      push Not at hdnexc hbnexc
      simp [phaseKet, wKet, hdnz, hdnexc, hbnz, hbnexc]
  · -- (1, 1) at (i, j)
    have h00 : (EuclideanSpace.single ((0 : Bit), (0 : Bit)) (1 : ℂ)) (1, 1) = 0 := by simp
    have h11 : (if s.a i + s.a j = 0 then (EuclideanSpace.single ((1 : Bit), (0 : Bit)) (1 : ℂ))
        else (↑(√(s.a i / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (1, 0) 1 +
          (↑(√(s.a j / (s.a i + s.a j))) : ℂ) • EuclideanSpace.single (0, 1) 1) (1, 1) = 0 := by
      split <;> simp
    erw [h00, h11, mul_zero, mul_zero, add_zero]
    have hdnz : d ≠ 0 := fun h => by
      have := congrFun h i; rw [hdi, hpair] at this; simp at this
    have hdnexc : ¬ ∃ m : Fin r, d = excited m := by
      rintro ⟨m, hm⟩
      by_cases hmi : m = i
      · subst hmi
        have := congrFun hm j
        rw [hdj, hpair, excited, Pi.single_eq_of_ne hij.symm] at this
        simp at this
      · have := congrFun hm i
        rw [hdi, hpair, excited, Pi.single_eq_of_ne (Ne.symm hmi)] at this
        simp at this
    push Not at hdnexc
    simp [phaseKet, wKet, hdnz, hdnexc]

theorem localIso_phase_samePairs {r : ℕ} {D : Fin r → Type} [∀ k, Fintype (D k)]
    (L₁ L₂ : ∀ k : Fin r, Qubit →L[ℂ] Register (D k))
    (h1 : ∀ k, (adjoint (L₁ k)).comp (L₁ k) = 1)
    (h2 : ∀ k, (adjoint (L₂ k)).comp (L₂ k) = 1)
    (s t : PhaseState (Fin r))
    (heq : piTensorOp L₁ (phaseKet s) = piTensorOp L₂ (phaseKet t)) :
    SamePairs univ s.a t.a := by
  have hsingle (i : Fin r) (_hi : i ∈ (univ : Finset (Fin r))) :
      detAt univ s.a i = detAt univ t.a i := by
    have hv1 := piReduce_vonNeumann_iso i L₁ h1 (phaseKet s)
    have hv2 := piReduce_vonNeumann_iso i L₂ h2 (phaseKet t)
    have heq_vn := vonNeumann_congr
      (piReduce_pos i (piTensorOp L₁ (phaseKet s)))
      (piReduce_pos i (piTensorOp L₂ (phaseKet t)))
      (congrArg (piReduceTo i) heq)
    rw [hv1, hv2] at heq_vn
    have hsR := vonNeumann_congr (piReduce_pos i (phaseKet s)) (reduce_pos i (phaseKet s))
      (piReduce_eq_reduce i (phaseKet s))
    have htR := vonNeumann_congr (piReduce_pos i (phaseKet t)) (reduce_pos i (phaseKet t))
      (piReduce_eq_reduce i (phaseKet t))
    rw [hsR, htR] at heq_vn
    change vEntropy (marginal s i) = vEntropy (marginal t i) at heq_vn
    rw [marginal_S s i, marginal_S t i] at heq_vn
    unfold partyS at heq_vn
    have hfeq : f (detAt univ s.a i) = f (detAt univ t.a i) :=
      mul_right_cancel₀ log_two_pos.ne' heq_vn
    exact f_strictMono.injOn (det_domain s.valid (mem_univ i))
      (det_domain t.valid (mem_univ i)) hfeq
  have hdouble (i : Fin r) (_hi : i ∈ (univ : Finset (Fin r)))
      (j : Fin r) (_hj : j ∈ (univ : Finset (Fin r))) (hij : i ≠ j) :
      (s.a i + s.a j) * ((∑ k, s.a k) - s.a i - s.a j) =
        (t.a i + t.a j) * ((∑ k, t.a k) - t.a i - t.a j) := by
    have hp_eq : pairSpaceIso D hij (piTensorOp L₁ (phaseKet s)) =
        pairSpaceIso D hij (piTensorOp L₂ (phaseKet t)) :=
      congrArg (pairSpaceIso D hij) heq
    rw [pairSpaceIso_piTensorOp hij L₁, pairSpaceIso_piTensorOp hij L₂] at hp_eq
    have hiso1 : ∀ u : PairSite i j,
        (adjoint (pairLocalOp hij L₁ u)).comp (pairLocalOp hij L₁ u) = 1 := by
      intro u; cases u with
      | none => exact tensor2Op_iso (L₁ i) (L₁ j) (h1 i) (h1 j)
      | some k => exact h1 k.1
    have hiso2 : ∀ u : PairSite i j,
        (adjoint (pairLocalOp hij L₂ u)).comp (pairLocalOp hij L₂ u) = 1 := by
      intro u; cases u with
      | none => exact tensor2Op_iso (L₂ i) (L₂ j) (h2 i) (h2 j)
      | some k => exact h2 k.1
    have hv1 := piReduce_vonNeumann_iso none (pairLocalOp hij L₁) hiso1
      (pairSpaceIso (fun _ => Bit) hij (phaseKet s))
    have hv2 := piReduce_vonNeumann_iso none (pairLocalOp hij L₂) hiso2
      (pairSpaceIso (fun _ => Bit) hij (phaseKet t))
    have heq_vn := vonNeumann_congr
      (piReduce_pos none (piTensorOp (pairLocalOp hij L₁)
        (pairSpaceIso (fun _ => Bit) hij (phaseKet s))))
      (piReduce_pos none (piTensorOp (pairLocalOp hij L₂)
        (pairSpaceIso (fun _ => Bit) hij (phaseKet t))))
      (congrArg (piReduceTo none) hp_eq)
    rw [hv1, hv2] at heq_vn
    have hps_vn := vonNeumann_congr
      (piReduce_pos none (pairSpaceIso (fun _ => Bit) hij (phaseKet s)))
      (piReduce_pos none (piTensorOp (pairEmbedOp s.a (i := i) (j := j))
        (phaseKet (collapsePhaseState s hij))))
      (congrArg (piReduceTo none) (pairSpaceIso_phaseKet s hij))
    have hpt_vn := vonNeumann_congr
      (piReduce_pos none (pairSpaceIso (fun _ => Bit) hij (phaseKet t)))
      (piReduce_pos none (piTensorOp (pairEmbedOp t.a (i := i) (j := j))
        (phaseKet (collapsePhaseState t hij))))
      (congrArg (piReduceTo none) (pairSpaceIso_phaseKet t hij))
    rw [hps_vn, hpt_vn] at heq_vn
    have hemb_s : ∀ u : PairSite i j,
        (adjoint (pairEmbedOp s.a (i := i) (j := j) u)).comp
          (pairEmbedOp s.a (i := i) (j := j) u) = 1 := by
      intro u; cases u with
      | none => exact embedPairQubitOp_iso (s.valid.nn i (mem_univ i)) (s.valid.nn j (mem_univ j))
      | some _ => change (adjoint (1 : Qubit →L[ℂ] Qubit)).comp 1 = 1; rw [ContinuousLinearMap.adjoint_one]; rfl
    have hemb_t : ∀ u : PairSite i j,
        (adjoint (pairEmbedOp t.a (i := i) (j := j) u)).comp
          (pairEmbedOp t.a (i := i) (j := j) u) = 1 := by
      intro u; cases u with
      | none => exact embedPairQubitOp_iso (t.valid.nn i (mem_univ i)) (t.valid.nn j (mem_univ j))
      | some _ => change (adjoint (1 : Qubit →L[ℂ] Qubit)).comp 1 = 1; rw [ContinuousLinearMap.adjoint_one]; rfl
    rw [piReduce_vonNeumann_iso none _ hemb_s (phaseKet (collapsePhaseState s hij)),
      piReduce_vonNeumann_iso none _ hemb_t (phaseKet (collapsePhaseState t hij))] at heq_vn
    have hred_eq (cs : PhaseState (PairSite i j)) :
        piReduceTo (α := fun _ => Bit) none (phaseKet cs) = reduceTo none (phaseKet cs) := by
      unfold piReduceTo reduceTo
      refine sum_congr rfl fun z _ => ?_
      have hsl : piSlice (α := fun _ => Bit) none (phaseKet cs) z =
          slice none (phaseKet cs) z := by
        ext a
        change phaseKet cs (splitFactorEquiv (fun _ : PairSite i j => Bit) none (a, z)) =
          phaseKet cs ((Equiv.funSplitAt none Bit).symm (a, z))
        refine congrArg (fun g => phaseKet cs g) (funext fun u => ?_)
        by_cases hu : u = none
        · subst hu; simp [splitFactorEquiv]
        · simp [splitFactorEquiv, hu]
      rw [hsl]
    have hvn_cs (cs : PhaseState (PairSite i j)) :
        vonNeumann (piReduceTo (α := fun _ => Bit) none (phaseKet cs)) (piReduce_pos none _) =
          partyS univ cs.a none := by
      rw [vonNeumann_congr (piReduce_pos none _) (reduce_pos none _) (hred_eq cs)]
      change vEntropy (marginal cs none) = partyS univ cs.a none
      exact marginal_S cs none
    rw [hvn_cs (collapsePhaseState s hij), hvn_cs (collapsePhaseState t hij)] at heq_vn
    unfold partyS at heq_vn
    have hfeq : f (detAt univ (collapsePhaseState s hij).a none) =
        f (detAt univ (collapsePhaseState t hij).a none) :=
      mul_right_cancel₀ log_two_pos.ne' heq_vn
    have hdet_eq := f_strictMono.injOn
      (det_domain (collapsePhaseState s hij).valid (mem_univ none))
      (det_domain (collapsePhaseState t hij).valid (mem_univ none)) hfeq
    have hdet_val (x : PhaseState (Fin r)) :
        detAt univ (collapsePhaseState x hij).a none =
          (x.a i + x.a j) * ((∑ k, x.a k) - x.a i - x.a j) := by
      rw [detAt, sum_erase_eq_sub (mem_univ none)]
      have htot : (∑ u : PairSite i j, (collapsePhaseState x hij).a u) = ∑ k : Fin r, x.a k := by
        dsimp only [collapsePhaseState]
        rw [Fintype.sum_option,
          ← add_sum_erase univ x.a (mem_univ i),
          ← add_sum_erase (univ.erase i) x.a (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
          ← add_assoc]
        congr 1
        have hsub : ((univ.erase i).erase j) =
            (univ : Finset {k : Fin r // k ≠ i ∧ k ≠ j}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          ext k; simp [and_comm]
        rw [hsub, sum_map]
        rfl
      rw [htot]
      dsimp only [collapsePhaseState]
      ring
    rwa [hdet_val s, hdet_val t] at hdet_eq
  exact pairs_of_cuts hsingle hdouble

theorem localIso_w_samePairs {r : ℕ} {E : Fin r → Type}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    [∀ k, CompleteSpace (E k)] [∀ k, FiniteDimensional ℂ (E k)]
    (U V : ∀ k : Fin r, Qubit →ₗᵢ[ℂ] E k)
    {a b : Fin r → ℝ} (ha : Valid univ a) (hb : Valid univ b)
    (heq : piTensorOp (fun k => toRegOp (U k).toContinuousLinearMap) (psi a) =
      piTensorOp (fun k => toRegOp (V k).toContinuousLinearMap) (psi b)) :
    SamePairs univ a b := by
  have hiso (W : ∀ k : Fin r, Qubit →ₗᵢ[ℂ] E k) (k : Fin r) :
      (adjoint (toRegOp (W k).toContinuousLinearMap)).comp
        (toRegOp (W k).toContinuousLinearMap) = 1 := by
    rw [toRegOp_gram]
    exact linearIsometry_adjoint_comp (W k)
  have hpa : phaseKet (startState ha) = psi a := rfl
  have hpb : phaseKet (startState hb) = psi b := rfl
  rw [← hpa, ← hpb] at heq
  exact localIso_phase_samePairs _ _ (hiso U) (hiso V) (startState ha) (startState hb) heq

end PairCutAndSamePairs

end
end S7
