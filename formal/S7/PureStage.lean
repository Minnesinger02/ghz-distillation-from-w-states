module

public import S7.PartySpace

/-! Multi-factor stages of arbitrary finite-dimensional Hilbert-space pure
instruments on W-family pure inputs, proving Born-probability and
classical-quantum entropy equivalence with triangular QR stages and
connecting the all-subset Salek-Winter constraints directly to Flow. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

abbrev BasisIdx (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] :=
  Fin (Module.finrank ℂ H)

def toRegIso (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : H ≃ₗᵢ[ℂ] Register (BasisIdx H) :=
  (stdOrthonormalBasis ℂ H).repr

def toRegOp {G H : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (T : G →L[ℂ] H) : G →L[ℂ] Register (BasisIdx H) :=
  (toRegIso H).toLinearIsometry.toContinuousLinearMap.comp T

theorem toRegOp_gram {G H : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (T : G →L[ℂ] H) :
    (adjoint (toRegOp T)).comp (toRegOp T) = (adjoint T).comp T := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  simp only [comp_apply, adjoint_inner_left, toRegOp,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.inner_map_map]

def toRegChannel {X H : Type} [Fintype X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (N : Channel X Qubit H) : Channel X Qubit (Register (BasisIdx H)) where
  K x := toRegOp (N.K x)
  complete := by
    simp_rw [toRegOp_gram]
    exact N.complete

theorem channel_basisIdx_nonempty {X H : Type} [Fintype X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (N : Channel X Qubit H) : Nonempty (BasisIdx H) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  let e₀ : Qubit := EuclideanSpace.single 0 1
  have hnorm : ∑ x : X, ‖(toRegChannel N).K x e₀‖ ^ 2 = ‖e₀‖ ^ 2 :=
    channel_norm (toRegChannel N) e₀
  have he0 : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [e₀]
  have hz (x : X) : ‖(toRegChannel N).K x e₀‖ ^ 2 = 0 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  simp_rw [hz] at hnorm
  rw [sum_const_zero, he0] at hnorm
  norm_num at hnorm

section QubitReduction
variable {r : ℕ}

theorem piSlice_eq_slice (j : Fin r) (x : Qubits (Fin r)) (z : Rest j Bit) :
    piSlice (α := fun _ => Bit) j x z = slice j x z := by
  ext a
  change x (splitFactorEquiv (fun _ : Fin r => Bit) j (a, z)) =
    x ((Equiv.funSplitAt j Bit).symm (a, z))
  refine congrArg (fun f => x f) (funext fun i => ?_)
  by_cases hi : i = j
  · subst i
    simp [splitFactorEquiv]
  · simp [splitFactorEquiv, hi]

theorem piReduce_eq_reduce (j : Fin r) (x : Qubits (Fin r)) :
    piReduceTo (α := fun _ => Bit) j x = reduceTo j x := by
  unfold piReduceTo reduceTo
  refine sum_congr rfl fun z _ => ?_
  rw [piSlice_eq_slice]

theorem piOp_id_qubits (ψ : Qubits (Fin r)) :
    piTensorOp (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) ψ = ψ := by
  ext d
  change (∑ b : Fin r → Bit, ψ b * ∏ i : Fin r,
    (EuclideanSpace.single (b i) (1 : ℂ) : Qubit) (d i)) = ψ d
  have hprod (b : Fin r → Bit) :
      (∏ i : Fin r, (EuclideanSpace.single (b i) (1 : ℂ) : Qubit) (d i)) =
        if b = d then 1 else 0 := by
    by_cases hbd : b = d
    · subst hbd
      rw [ite_eq_left rfl]
      exact prod_eq_one fun i _ => by simp
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hbd
      rw [ite_eq_right hbd]
      exact prod_eq_zero (mem_univ i₀) (by simp [Ne.symm hi₀])
  simp_rw [hprod]
  rw [sum_eq_single d]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem atSite_piTensorOp (k : Fin r) (A : Qubit →L[ℂ] Qubit)
    (L : Fin r → Qubit →L[ℂ] Qubit) (hk : L k = 1) (ψ : Qubits (Fin r)) :
    atSite k A (piTensorOp L ψ) = piTensorOp (Function.update L k A) ψ := by
  ext d
  change A (fibre k (piTensorOp L ψ) d) (d k) =
    ∑ b : Fin r → Bit, ψ b *
      ∏ i : Fin r, (Function.update L k A i) (EuclideanSpace.single (b i) 1) (d i)
  have hfib : fibre k (piTensorOp L ψ) d =
      ∑ b : Fin r → Bit,
        (ψ b * ∏ i ∈ univ.erase k, L i (EuclideanSpace.single (b i) 1) (d i)) •
          (EuclideanSpace.single (b k) (1 : ℂ) : Qubit) := by
    ext dk
    rw [blocks_sum_apply]
    change (∑ b : Fin r → Bit, ψ b *
        ∏ i : Fin r, L i (EuclideanSpace.single (b i) 1) (Function.update d k dk i)) =
      ∑ b : Fin r → Bit,
        (ψ b * ∏ i ∈ univ.erase k, L i (EuclideanSpace.single (b i) 1) (d i)) *
          (EuclideanSpace.single (b k) (1 : ℂ) : Qubit) dk
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_prod_erase univ (fun i =>
      L i (EuclideanSpace.single (b i) 1) (Function.update d k dk i)) (mem_univ k)]
    rw [hk, Function.update_self]
    have her : (∏ i ∈ univ.erase k,
        L i (EuclideanSpace.single (b i) 1) (Function.update d k dk i)) =
        ∏ i ∈ univ.erase k, L i (EuclideanSpace.single (b i) 1) (d i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [her]
    change ψ b * ((EuclideanSpace.single (b k) (1 : ℂ) : Qubit) dk * _) = _
    ring
  rw [hfib, map_sum, blocks_sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_prod_erase univ (fun i =>
    (Function.update L k A i) (EuclideanSpace.single (b i) 1) (d i)) (mem_univ k)]
  rw [Function.update_self]
  have her : (∏ i ∈ univ.erase k,
      (Function.update L k A i) (EuclideanSpace.single (b i) 1) (d i)) =
      ∏ i ∈ univ.erase k, L i (EuclideanSpace.single (b i) 1) (d i) :=
    prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [her]
  ring

theorem prefixOp_eq_piTensorOp {X : Fin r → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, QR (X i)) (ψ : Qubits (Fin r)) :
    ∀ (m : ℕ) (_hm : m ≤ r) (z : Prefix X m),
      prefixOp K m z ψ =
        piTensorOp (fun i : Fin r =>
          if h : i.val < m then triangular (K i).toTri (z ⟨i, h⟩) else 1) ψ
  | 0, _, _ => (piOp_id_qubits ψ).symm
  | m + 1, hle, z => by
    have hm : m < r := Nat.lt_of_succ_le hle
    obtain ⟨p, rfl⟩ := (stepEquiv X hm).surjective z
    have hop0 : prefixOp K (m + 1) (stepEquiv X hm p) =
        atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2) * prefixOp K m p.1 := by
      change (if h : m < r then
        atSite ⟨m, h⟩ (triangular (K ⟨m, h⟩).toTri ((stepEquiv X h).symm (stepEquiv X hm p)).2) *
          prefixOp K m ((stepEquiv X h).symm (stepEquiv X hm p)).1
        else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hm), Equiv.symm_apply_apply]
    have hop : prefixOp K (m + 1) (stepEquiv X hm p) ψ =
        atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2) (prefixOp K m p.1 ψ) :=
      congrArg (fun T => T ψ) hop0
    rw [hop, prefixOp_eq_piTensorOp K ψ m (le_of_lt hm) p.1]
    let Lm : Fin r → Qubit →L[ℂ] Qubit :=
      fun i => if h : i.val < m then triangular (K i).toTri (p.1 ⟨i, h⟩) else 1
    have hLm : Lm ⟨m, hm⟩ = 1 := by
      dsimp only [Lm]
      exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl m))
    change atSite ⟨m, hm⟩ (triangular (K ⟨m, hm⟩).toTri p.2) (piTensorOp Lm ψ) = _
    rw [atSite_piTensorOp ⟨m, hm⟩ _ Lm hLm ψ]
    refine congrArg (fun L => piTensorOp L ψ) (funext fun i => ?_)
    by_cases hik : i = ⟨m, hm⟩
    · subst hik
      rw [Function.update_self]
      have hlt : (⟨m, hm⟩ : Fin r).val < m + 1 := Nat.lt_succ_self m
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hp2 : stepEquiv X hm p ⟨⟨m, hm⟩, hlt⟩ = p.2 :=
        congrArg Prod.snd ((stepEquiv X hm).left_inv p)
      rw [hp2]
    · rw [Function.update_of_ne hik]
      by_cases hi : i.val < m
      · have hi' : i.val < m + 1 := Nat.lt_succ_of_lt hi
        have hp1 : stepEquiv X hm p ⟨i, hi'⟩ = p.1 ⟨i, hi⟩ :=
          dite_eq_left_of_eq_true (eq_true hi)
        dsimp only [Lm]
        rw [dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_left_of_eq_true (eq_true hi'), hp1]
      · have hne_val : i.val ≠ m := fun he => hik (Fin.ext he)
        have hi' : ¬ i.val < m + 1 := fun h =>
          hi (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne_val)
        dsimp only [Lm]
        rw [dite_eq_right_of_eq_false (eq_false hi),
          dite_eq_right_of_eq_false (eq_false hi')]

theorem stageOp_ket {X : Fin r → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) (y : ∀ i, X i) :
    piTensorOp (fun i => triangular (K i).toTri (y i)) (phaseKet s) =
      (↑(√(stageProb K s y)) : ℂ) • phaseKet (stageState K s y) := by
  have heq : (fun i : Fin r =>
      if h : i.val < r then triangular (K i).toTri (((fullEquiv X).symm y) ⟨i, h⟩) else 1) =
      (fun i => triangular (K i).toTri (y i)) := by
    funext i
    rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
    rfl
  rw [← heq, ← prefixOp_eq_piTensorOp K (phaseKet s) r le_rfl ((fullEquiv X).symm y)]
  exact prefixOp_ket K s r ((fullEquiv X).symm y)

theorem stageOp_norm_sq {X : Fin r → Type} [∀ i, Fintype (X i)]
    (K : ∀ i, QR (X i)) (s : PhaseState (Fin r)) (y : ∀ i, X i) :
    ‖piTensorOp (fun i => triangular (K i).toTri (y i)) (phaseKet s)‖ ^ 2 =
      stageProb K s y := by
  rw [stageOp_ket, norm_smul, phase_unit, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (stageProb_nn K s y)]

theorem piReduce_piTensorOp_formula {D : Fin r → Type} [∀ i, Fintype (D i)]
    (j : Fin r) (L : ∀ i, Qubit →L[ℂ] Register (D i)) (ψ : Qubits (Fin r))
    (u v : Register (D j)) :
    ⟪u, piReduceTo j (piTensorOp L ψ) v⟫_ℂ =
      ∑ b : Fin r → Bit, ∑ b' : Fin r → Bit,
        (conj (ψ b) * ψ b') *
          (⟪EuclideanSpace.single (b j) 1, adjoint (L j) v⟫_ℂ *
            ⟪adjoint (L j) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
          ∏ i : {i : Fin r // i ≠ j},
            ⟪EuclideanSpace.single (b i.1) 1,
              ((adjoint (L i.1)).comp (L i.1)) (EuclideanSpace.single (b' i.1) 1)⟫_ℂ := by
  rw [piReduce_inner]
  let w : PiRest D j → Qubit := fun z =>
    ∑ b : Fin r → Bit,
      (ψ b * ∏ i : {i : Fin r // i ≠ j},
        L i.1 (EuclideanSpace.single (b i.1) 1) (z i)) •
        (EuclideanSpace.single (b j) (1 : ℂ) : Qubit)
  have hslice (z : PiRest D j) :
      piSlice j (piTensorOp L ψ) z = L j (w z) := by
    ext dj
    dsimp only [w]
    rw [map_sum]
    simp_rw [map_smul]
    rw [blocks_sum_apply]
    change (∑ b : Fin r → Bit, ψ b *
        ∏ i : Fin r, L i (EuclideanSpace.single (b i) 1)
          (splitFactorEquiv D j (dj, z) i)) =
      ∑ b : Fin r → Bit,
        ((ψ b * ∏ i : {i : Fin r // i ≠ j},
          L i.1 (EuclideanSpace.single (b i.1) 1) (z i)) •
          L j (EuclideanSpace.single (b j) 1)) dj
    refine sum_congr rfl fun b _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, ← (optionEraseEquiv j).prod_comp, Fintype.prod_option]
    have h0 : L (optionEraseEquiv j none) (EuclideanSpace.single (b (optionEraseEquiv j none)) 1)
        (splitFactorEquiv D j (dj, z) (optionEraseEquiv j none)) =
        L j (EuclideanSpace.single (b j) 1) dj := by
      have hoe : optionEraseEquiv j none = j := rfl
      have hsp : splitFactorEquiv D j (dj, z) j = dj := by
        change (if h : j = j then cast _ dj else _) = dj
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rfl
      rw [hoe, hsp]
    have hrest : (∏ x : {i : Fin r // i ≠ j},
        L (optionEraseEquiv j (some x))
          (EuclideanSpace.single (b (optionEraseEquiv j (some x))) 1)
          (splitFactorEquiv D j (dj, z) (optionEraseEquiv j (some x)))) =
        ∏ i : {i : Fin r // i ≠ j}, L i.1 (EuclideanSpace.single (b i.1) 1) (z i) := by
      refine prod_congr rfl fun i _ => ?_
      have hoe : optionEraseEquiv j (some i) = i.1 := rfl
      have hsp : splitFactorEquiv D j (dj, z) i.1 = z i :=
        dite_eq_right_of_eq_false (eq_false i.2)
      rw [hoe, hsp]
    rw [h0, hrest]
    ring
  simp_rw [hslice]
  have hadj (z : PiRest D j) :
      ⟪L j (w z), v⟫_ℂ * ⟪u, L j (w z)⟫_ℂ =
        ⟪w z, adjoint (L j) v⟫_ℂ * ⟪adjoint (L j) u, w z⟫_ℂ := by
    rw [adjoint_inner_right, adjoint_inner_left]
  simp_rw [hadj]
  have hexp (z : PiRest D j) :
      ⟪w z, adjoint (L j) v⟫_ℂ * ⟪adjoint (L j) u, w z⟫_ℂ =
        ∑ b : Fin r → Bit, ∑ b' : Fin r → Bit,
          (conj (ψ b) * ψ b') *
            (⟪EuclideanSpace.single (b j) 1, adjoint (L j) v⟫_ℂ *
              ⟪adjoint (L j) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
            ∏ i : {i : Fin r // i ≠ j},
              ⟪L i.1 (EuclideanSpace.single (b i.1) 1) (z i),
                L i.1 (EuclideanSpace.single (b' i.1) 1) (z i)⟫_ℂ := by
    dsimp only [w]
    rw [sum_inner, inner_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [map_mul, map_prod, RCLike.inner_apply]
    have hp : (∏ i : {i : Fin r // i ≠ j},
        L i.1 (EuclideanSpace.single (b' i.1) 1) (z i)) *
        (∏ i : {i : Fin r // i ≠ j},
          conj (L i.1 (EuclideanSpace.single (b i.1) 1) (z i))) =
        ∏ i : {i : Fin r // i ≠ j},
          (L i.1 (EuclideanSpace.single (b' i.1) 1) (z i) *
            conj (L i.1 (EuclideanSpace.single (b i.1) 1) (z i))) :=
      prod_mul_distrib.symm
    linear_combination
      (conj (ψ b) * ψ b' *
        ⟪EuclideanSpace.single (b j) (1 : ℂ), adjoint (L j) v⟫_ℂ *
        ⟪adjoint (L j) u, EuclideanSpace.single (b' j) (1 : ℂ)⟫_ℂ) * hp
  simp_rw [hexp]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => ?_
  rw [← mul_sum, ← Fintype.prod_sum (fun (i : {i : Fin r // i ≠ j}) zi =>
    ⟪L i.1 (EuclideanSpace.single (b i.1) 1) zi,
      L i.1 (EuclideanSpace.single (b' i.1) 1) zi⟫_ℂ)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [comp_apply, adjoint_inner_right, PiLp.inner_apply]

theorem piReduce_piTensorOp_sandwich {D : Fin r → Type} [∀ i, Fintype (D i)]
    (j : Fin r) (L : ∀ i, Qubit →L[ℂ] Register (D i))
    (G : Fin r → Qubit →L[ℂ] Qubit) (hGj : G j = 1)
    (hgram : ∀ i, i ≠ j → (adjoint (L i)).comp (L i) = (adjoint (G i)).comp (G i))
    (ψ : Qubits (Fin r)) :
    piReduceTo j (piTensorOp L ψ) =
      (L j).comp ((reduceTo j (piTensorOp G ψ)).comp (adjoint (L j))) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [piReduce_piTensorOp_formula j L ψ u v]
  change _ = ⟪u, L j (reduceTo j (piTensorOp G ψ) (adjoint (L j) v))⟫_ℂ
  rw [← adjoint_inner_left, ← piReduce_eq_reduce j (piTensorOp G ψ),
    piReduce_piTensorOp_formula j G ψ (adjoint (L j) u) (adjoint (L j) v)]
  have hadj1 : adjoint (G j) = 1 := by rw [hGj]; exact ContinuousLinearMap.adjoint_one
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [hadj1, one_apply_eq_self, one_apply_eq_self]
  congr 1
  exact prod_congr rfl fun i _ => by rw [hgram i.1 i.2]

theorem piReduce_single_sum_sandwich {X D : Fin r → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (D i)]
    (N : ∀ i, Channel (X i) Qubit (Register (D i)))
    (j : Fin r) (u₀ : X j) (ψ : Qubits (Fin r)) :
    (∑ y ∈ univ.filter (fun y : ∀ i, X i => y j = u₀),
      piReduceTo j (piTensorOp (fun i => (N i).K (y i)) ψ)) =
      ((N j).K u₀).comp ((reduceTo j ψ).comp (adjoint ((N j).K u₀))) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [sum_apply, inner_sum]
  simp_rw [piReduce_piTensorOp_formula j _ ψ u v]
  let er : (∀ i : {i : Fin r // i ≠ j}, X i.1) ↪ (∀ i, X i) := {
    toFun := fun yr => splitFactorEquiv X j (u₀, yr)
    inj' := fun yr₁ yr₂ h => Prod.mk.inj ((splitFactorEquiv X j).injective h) |>.2 }
  have hmap : univ.filter (fun y : ∀ i, X i => y j = u₀) = univ.map er := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hy
      refine ⟨(splitFactorEquiv X j).symm y |>.2, ?_⟩
      have h1 : ((splitFactorEquiv X j).symm y).1 = u₀ := hy
      have hpair : (u₀, ((splitFactorEquiv X j).symm y).2) = (splitFactorEquiv X j).symm y :=
        Prod.ext h1.symm rfl
      change splitFactorEquiv X j (u₀, ((splitFactorEquiv X j).symm y).2) = y
      rw [hpair, Equiv.apply_symm_apply]
    · rintro ⟨yr, rfl⟩
      change splitFactorEquiv X j (u₀, yr) j = u₀
      simp [splitFactorEquiv]
  rw [hmap, sum_map]
  have hev (yr : ∀ i : {i : Fin r // i ≠ j}, X i.1) :
      er yr j = u₀ ∧ ∀ i : {i : Fin r // i ≠ j}, er yr i.1 = yr i :=
    ⟨by simp [er, splitFactorEquiv], fun i => by simp [er, splitFactorEquiv, i.2]⟩
  simp_rw [(hev _).1]
  rw [sum_comm]
  have hswap : (∑ b : Fin r → Bit, ∑ yr : ∀ i : {i : Fin r // i ≠ j}, X i.1,
      ∑ b' : Fin r → Bit,
        (conj (ψ b) * ψ b') *
          (⟪EuclideanSpace.single (b j) 1, adjoint ((N j).K u₀) v⟫_ℂ *
            ⟪adjoint ((N j).K u₀) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
          ∏ i : {i : Fin r // i ≠ j},
            ⟪EuclideanSpace.single (b i.1) 1,
              ((adjoint ((N i.1).K (er yr i.1))).comp ((N i.1).K (er yr i.1)))
                (EuclideanSpace.single (b' i.1) 1)⟫_ℂ) =
      ∑ b : Fin r → Bit, ∑ b' : Fin r → Bit,
        (conj (ψ b) * ψ b') *
          (⟪EuclideanSpace.single (b j) 1, adjoint ((N j).K u₀) v⟫_ℂ *
            ⟪adjoint ((N j).K u₀) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
          ∑ yr : ∀ i : {i : Fin r // i ≠ j}, X i.1,
            ∏ i : {i : Fin r // i ≠ j},
              ⟪EuclideanSpace.single (b i.1) 1,
                ((adjoint ((N i.1).K (yr i))).comp ((N i.1).K (yr i)))
                  (EuclideanSpace.single (b' i.1) 1)⟫_ℂ := by
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_
    rw [← mul_sum]
    congr 1
    refine sum_congr rfl fun yr _ => prod_congr rfl fun i _ => ?_
    rw [(hev yr).2 i]
  rw [hswap]
  change _ = ⟪u, ((N j).K u₀) (reduceTo j ψ (adjoint ((N j).K u₀) v))⟫_ℂ
  have hred : reduceTo j ψ =
      piReduceTo j (piTensorOp (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) ψ) := by
    rw [piReduce_eq_reduce, piOp_id_qubits]
  rw [← adjoint_inner_left, hred,
    piReduce_piTensorOp_formula j (fun _ : Fin r => (1 : Qubit →L[ℂ] Qubit)) ψ
      (adjoint ((N j).K u₀) u) (adjoint ((N j).K u₀) v)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_apply_eq_self]
  congr 1
  rw [← Fintype.prod_sum (fun (i : {i : Fin r // i ≠ j}) yi =>
    ⟪EuclideanSpace.single (b i.1) 1,
      ((adjoint ((N i.1).K yi)).comp ((N i.1).K yi))
        (EuclideanSpace.single (b' i.1) 1)⟫_ℂ)]
  refine prod_congr rfl fun i _ => ?_
  rw [← inner_sum, ← sum_apply, (N i.1).complete]
  simp

end QubitReduction

section PureFactor
variable {r : ℕ} {X : Fin r → Type} {E : Fin r → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  (M : ∀ i, Channel (X i) Qubit (E i)) (s : PhaseState (Fin r))

def pureFactorRaw (y : ∀ i, X i) : PartySpace (Fin r) (fun i => BasisIdx (E i)) :=
  piTensorOp (fun i => toRegOp ((M i).K (y i))) (phaseKet s)

def pureFactorProb (y : ∀ i, X i) : ℝ :=
  ‖pureFactorRaw M s y‖ ^ 2

def defaultFactorKet : PartySpace (Fin r) (fun i => BasisIdx (E i)) :=
  EuclideanSpace.single
    (fun i => ⟨0, Fin.pos_iff_nonempty.mpr (channel_basisIdx_nonempty (M i))⟩) 1

omit [∀ i, DecidableEq (X i)] in
theorem defaultFactorKet_unit : ‖defaultFactorKet M‖ = 1 := by
  have hsq : ‖defaultFactorKet M‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let d₀ : ∀ i, BasisIdx (E i) :=
      fun i => ⟨0, Fin.pos_iff_nonempty.mpr (channel_basisIdx_nonempty (M i))⟩
    rw [sum_eq_single d₀]
    · simp [defaultFactorKet, d₀]
    · intro d _ hd; simp [defaultFactorKet, d₀, hd]
    · simp
  nlinarith [norm_nonneg (defaultFactorKet M)]

def pureFactorPost (y : ∀ i, X i) : PartySpace (Fin r) (fun i => BasisIdx (E i)) :=
  if pureFactorProb M s y = 0 then defaultFactorKet M
  else (Complex.ofReal ((√(pureFactorProb M s y))⁻¹)) • pureFactorRaw M s y

omit [∀ i, DecidableEq (X i)] in
theorem pureFactorPost_unit (y : ∀ i, X i) : ‖pureFactorPost M s y‖ = 1 := by
  unfold pureFactorPost
  by_cases h : pureFactorProb M s y = 0
  · rw [ite_eq_left h]
    exact defaultFactorKet_unit M
  · rw [ite_eq_right h, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
    have hp : 0 < pureFactorProb M s y :=
      (sq_nonneg ‖pureFactorRaw M s y‖).lt_of_ne' h
    have hnr : √(pureFactorProb M s y) = ‖pureFactorRaw M s y‖ :=
      Real.sqrt_sq (norm_nonneg _)
    rw [hnr, inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 => by simp [pureFactorProb, h0] at h)]

omit [∀ i, DecidableEq (X i)] in
theorem pureFactorRaw_eq_smul (y : ∀ i, X i) :
    pureFactorRaw M s y =
      (Complex.ofReal (√(pureFactorProb M s y))) • pureFactorPost M s y := by
  unfold pureFactorPost
  by_cases h : pureFactorProb M s y = 0
  · have hr0 : pureFactorRaw M s y = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    rw [ite_eq_left h, h, Real.sqrt_zero, hr0]
    exact (zero_smul ℂ _).symm
  · have hp : 0 < pureFactorProb M s y :=
      (sq_nonneg ‖pureFactorRaw M s y‖).lt_of_ne' h
    rw [ite_eq_right h, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne', Complex.ofReal_one, one_smul]

omit [∀ i, DecidableEq (X i)] in
theorem pureFactor_reduce_raw (j : Fin r) (y : ∀ i, X i) :
    piReduceTo j (pureFactorRaw M s y) =
      (pureFactorProb M s y : ℂ) • piReduceTo j (pureFactorPost M s y) := by
  rw [pureFactorRaw_eq_smul M s y]
  unfold piReduceTo
  have hsl (z) :
      piSlice j ((Complex.ofReal (√(pureFactorProb M s y))) • pureFactorPost M s y) z =
        (Complex.ofReal (√(pureFactorProb M s y))) • piSlice j (pureFactorPost M s y) z := rfl
  simp_rw [hsl]
  rw [smul_sum]
  refine sum_congr rfl fun z _ => ?_
  apply ContinuousLinearMap.ext
  intro u
  simp only [rankOne_apply, smul_apply, inner_smul_left, Complex.conj_ofReal, smul_smul]
  have hnn : 0 ≤ pureFactorProb M s y := sq_nonneg _
  have hsq : Complex.ofReal (√(pureFactorProb M s y)) *
      Complex.ofReal (√(pureFactorProb M s y)) = (pureFactorProb M s y : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  congr 1
  linear_combination ⟪piSlice j (pureFactorPost M s y) z, u⟫_ℂ * hsq

omit [∀ i, DecidableEq (X i)] in
theorem pureFactorProb_eq (K : ∀ i, QR (X i))
    (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
      (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x))
    (y : ∀ i, X i) :
    pureFactorProb M s y = stageProb K s y := by
  unfold pureFactorProb pureFactorRaw
  rw [piOp_norm_sq_eq_of_gram _ (fun i => triangular (K i).toTri (y i))
    (fun i => (toRegOp_gram ((M i).K (y i))).trans (hgram i (y i))),
    stageOp_norm_sq]

omit [∀ i, DecidableEq (X i)] in
theorem pureFactor_cond_vonNeumann (K : ∀ i, QR (X i))
    (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
      (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x))
    (j : Fin r) (y : ∀ i, X i) (hpos : 0 < stageProb K s y) :
    vonNeumann (piReduceTo j (pureFactorPost M s y)) (piReduce_pos _ _) =
      vonNeumann (reduceTo j (phaseKet (stageState K s y))) (reduce_pos _ _) := by
  let L : ∀ i, Qubit →L[ℂ] Register (BasisIdx (E i)) := fun i => toRegOp ((M i).K (y i))
  let T : ∀ i, Qubit →L[ℂ] Qubit := fun i => triangular (K i).toTri (y i)
  let G : Fin r → Qubit →L[ℂ] Qubit := fun i => if i = j then 1 else T i
  have hGj : G j = 1 := ite_eq_left rfl
  have hgL (i : Fin r) (hi : i ≠ j) : (adjoint (L i)).comp (L i) = (adjoint (G i)).comp (G i) := by
    dsimp only [L, G]
    rw [ite_eq_right hi, toRegOp_gram]
    exact hgram i (y i)
  have hgT (i : Fin r) (hi : i ≠ j) : (adjoint (T i)).comp (T i) = (adjoint (G i)).comp (G i) := by
    dsimp only [G]
    rw [ite_eq_right hi]
  let σ : Qubit →L[ℂ] Qubit :=
    (Complex.ofReal ((stageProb K s y)⁻¹)) • reduceTo j (piTensorOp G (phaseKet s))
  have hσ : 0 ≤ σ := smul_op_nonneg (inv_nonneg.mpr hpos.le) (reduce_pos _ _)
  have hp_eq : pureFactorProb M s y = stageProb K s y := pureFactorProb_eq M s K hgram y
  have hL_op : piReduceTo j (pureFactorPost M s y) = (L j).comp (σ.comp (adjoint (L j))) := by
    have h1 := piReduce_piTensorOp_sandwich j L G hGj hgL (phaseKet s)
    change piReduceTo j (pureFactorRaw M s y) = _ at h1
    rw [pureFactor_reduce_raw, hp_eq] at h1
    have h2 := congrArg (fun A => (Complex.ofReal ((stageProb K s y)⁻¹)) • A) h1
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_smul] at h2
    refine h2.trans ?_
    ext v; simp [σ]
  have hT_op : reduceTo j (phaseKet (stageState K s y)) = (T j).comp (σ.comp (adjoint (T j))) := by
    have h1 := piReduce_piTensorOp_sandwich j T G hGj hgT (phaseKet s)
    rw [piReduce_eq_reduce, stageOp_ket] at h1
    have hscale : reduceTo j ((↑(√(stageProb K s y)) : ℂ) • phaseKet (stageState K s y)) =
        (stageProb K s y : ℂ) • reduceTo j (phaseKet (stageState K s y)) := by
      unfold reduceTo
      have hsl (z) :
          slice j ((↑(√(stageProb K s y)) : ℂ) • phaseKet (stageState K s y)) z =
            (↑(√(stageProb K s y)) : ℂ) • slice j (phaseKet (stageState K s y)) z := rfl
      simp_rw [hsl]
      rw [smul_sum]
      refine sum_congr rfl fun z _ => ?_
      apply ContinuousLinearMap.ext
      intro u
      simp only [rankOne_apply, smul_apply, inner_smul_left, Complex.conj_ofReal, smul_smul]
      have hsq : (↑(√(stageProb K s y)) : ℂ) * (↑(√(stageProb K s y)) : ℂ) =
          (stageProb K s y : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      congr 1
      linear_combination ⟪slice j (phaseKet (stageState K s y)) z, u⟫_ℂ * hsq
    rw [hscale] at h1
    have h2 := congrArg (fun A => (Complex.ofReal ((stageProb K s y)⁻¹)) • A) h1
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_smul] at h2
    refine h2.trans ?_
    ext v; simp [σ]
  have hL_vn : vonNeumann (piReduceTo j (pureFactorPost M s y)) (piReduce_pos _ _) =
      vonNeumann ((L j).comp (σ.comp (adjoint (L j)))) (sandwich_nonneg (L j) hσ) := by
    congr 1
  have hT_vn : vonNeumann (reduceTo j (phaseKet (stageState K s y))) (reduce_pos _ _) =
      vonNeumann ((T j).comp (σ.comp (adjoint (T j)))) (sandwich_nonneg (T j) hσ) := by
    congr 1
  rw [hL_vn, hT_vn]
  exact gram_vonNeumann (L j) (T j) ((toRegOp_gram _).trans (hgram j (y j))) σ hσ

def pureSingleOp (j : Fin r) (u : X j) :
    Register (BasisIdx (E j)) →L[ℂ] Register (BasisIdx (E j)) :=
  let p := ∑ y ∈ univ.filter (fun y : ∀ i, X i => y j = u), pureFactorProb M s y
  (Complex.ofReal (p⁻¹)) •
    ((toRegOp ((M j).K u)).comp ((reduceTo j (phaseKet s)).comp (adjoint (toRegOp ((M j).K u)))))

theorem pureSingleOp_pos (j : Fin r) (u : X j) : 0 ≤ pureSingleOp M s j u :=
  smul_op_nonneg (inv_nonneg.mpr (sum_nonneg fun _ _ => sq_nonneg _))
    (sandwich_nonneg _ (reduce_pos _ _))

theorem pureFactor_single_sum (j : Fin r) (u : X j) :
    (∑ y ∈ univ.filter (fun y : ∀ i, X i => y j = u),
      (pureFactorProb M s y : ℂ) • piReduceTo j (pureFactorPost M s y)) =
    ((toRegOp ((M j).K u)).comp ((reduceTo j (phaseKet s)).comp
      (adjoint (toRegOp ((M j).K u))))) := by
  simp_rw [← pureFactor_reduce_raw M s j]
  exact piReduce_single_sum_sandwich (fun i => toRegChannel (M i)) j u (phaseKet s)

theorem pureSingleOp_trace1 (K : ∀ i, QR (X i))
    (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
      (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x))
    (j : Fin r) (u : X j) (hpos : 0 < outProb (K j) j s u) :
    trState (pureSingleOp M s j u) 1 = 1 := by
  have hp_sum : (∑ y ∈ univ.filter (fun y : ∀ i, X i => y j = u), pureFactorProb M s y) =
      outProb (K j) j s u := by
    simp_rw [pureFactorProb_eq M s K hgram]
    exact stage_single_prob K s j u
  unfold pureSingleOp
  dsimp only
  rw [hp_sum, ← pureFactor_single_sum M s j u, trState_smul_real, trState_finset_sum]
  simp_rw [trState_smul_real, piReduce_trace1 j (pureFactorPost_unit M s _), mul_one,
    pureFactorProb_eq M s K hgram, stage_single_prob K s j u]
  exact inv_mul_cancel₀ hpos.ne'

theorem pureSingleOp_vonNeumann (K : ∀ i, QR (X i))
    (hgram : ∀ i x, (adjoint ((M i).K x)).comp ((M i).K x) =
      (adjoint (triangular (K i).toTri x)).comp (triangular (K i).toTri x))
    (j : Fin r) (u : X j) (hpos : 0 < outProb (K j) j s u) :
    vonNeumann (pureSingleOp M s j u) (pureSingleOp_pos M s j u) =
      vonNeumann (reduceTo j (phaseKet (advance (K j) j s u))) (reduce_pos _ _) := by
  let L := toRegOp ((M j).K u)
  let T := triangular (K j).toTri u
  let σ : Qubit →L[ℂ] Qubit :=
    (Complex.ofReal ((outProb (K j) j s u)⁻¹)) • reduceTo j (phaseKet s)
  have hσ : 0 ≤ σ := smul_op_nonneg (inv_nonneg.mpr hpos.le) (reduce_pos _ _)
  have hp_sum : (∑ y ∈ univ.filter (fun y : ∀ i, X i => y j = u), pureFactorProb M s y) =
      outProb (K j) j s u := by
    simp_rw [pureFactorProb_eq M s K hgram]
    exact stage_single_prob K s j u
  have hL_eq : pureSingleOp M s j u = L.comp (σ.comp (adjoint L)) := by
    unfold pureSingleOp
    dsimp only
    rw [hp_sum]
    ext v; simp [L, σ]
  have hT_sum := piReduce_single_sum_sandwich (fun i => triChannel (K i).toTri) j u (phaseKet s)
  have hT_term (y : ∀ i, X i) :
      piReduceTo j (piTensorOp (fun i => (triChannel (K i).toTri).K (y i)) (phaseKet s)) =
        (stageProb K s y : ℂ) • reduceTo j (phaseKet (stageState K s y)) := by
    change piReduceTo j (piTensorOp (fun i => triangular (K i).toTri (y i)) (phaseKet s)) = _
    rw [piReduce_eq_reduce, stageOp_ket]
    unfold reduceTo
    have hsl (z) :
        slice j ((↑(√(stageProb K s y)) : ℂ) • phaseKet (stageState K s y)) z =
          (↑(√(stageProb K s y)) : ℂ) • slice j (phaseKet (stageState K s y)) z := rfl
    simp_rw [hsl]
    rw [smul_sum]
    refine sum_congr rfl fun z _ => ?_
    apply ContinuousLinearMap.ext
    intro w
    simp only [rankOne_apply, smul_apply, inner_smul_left, Complex.conj_ofReal, smul_smul]
    have hsq : (↑(√(stageProb K s y)) : ℂ) * (↑(√(stageProb K s y)) : ℂ) =
        (stageProb K s y : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (stageProb_nn K s y)]
    congr 1
    linear_combination ⟪slice j (phaseKet (stageState K s y)) z, w⟫_ℂ * hsq
  simp_rw [hT_term] at hT_sum
  rw [stage_single_op K s j u] at hT_sum
  have hT_eq : reduceTo j (phaseKet (advance (K j) j s u)) = T.comp (σ.comp (adjoint T)) := by
    have h2 := congrArg (fun A => (Complex.ofReal ((outProb (K j) j s u)⁻¹)) • A) hT_sum
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_smul] at h2
    refine h2.trans ?_
    ext v; simp [T, σ, triChannel]
  have hL_vn : vonNeumann (pureSingleOp M s j u) (pureSingleOp_pos M s j u) =
      vonNeumann (L.comp (σ.comp (adjoint L))) (sandwich_nonneg L hσ) := by
    congr 1
  have hT_vn : vonNeumann (reduceTo j (phaseKet (advance (K j) j s u))) (reduce_pos _ _) =
      vonNeumann (T.comp (σ.comp (adjoint T))) (sandwich_nonneg T hσ) := by
    congr 1
  rw [hL_vn, hT_vn]
  exact gram_vonNeumann L T ((toRegOp_gram _).trans (hgram j u)) σ hσ

end PureFactor

section JointPureStage
variable {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
  {X : F → Fin r → Type} {E : F → Fin r → Type}
  [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
  [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
  [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
  (M : ∀ f i, Channel (X f i) Qubit (E f i)) (s : F → PhaseState (Fin r))

def chooseQR : ∀ f i, QR (X f i) :=
  fun f i => Classical.choose (channel_to_qr (M f i))

omit [Fintype F] [DecidableEq F] [∀ f i, DecidableEq (X f i)] [∀ f i, FiniteDimensional ℂ (E f i)] in
theorem chooseQR_gram (f : F) (i : Fin r) (x : X f i) :
    (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (chooseQR M f i).toTri x)).comp
        (triangular (chooseQR M f i).toTri x) :=
  Classical.choose_spec (channel_to_qr (M f i)) x

def jointPureStage :
    StageOut (Fin r) (fun i => ∀ f : F, X f i)
      (fun j => PartySpace F (fun f => BasisIdx (E f j))) where
  P x := ∏ f : F, pureFactorProb (M f) (s f) (fun i => x i f)
  nn x := prod_nonneg fun f _ => sq_nonneg _
  total := by
    simp_rw [pureFactorProb_eq (M _) (s _) (chooseQR M _) (chooseQR_gram M _)]
    exact (jointQRStage (chooseQR M) s).total
  B j x := piReduceTo j (piCollectKet (fun f => pureFactorPost (M f) (s f) (fun i => x i f)))
  pos j _ := piReduce_pos j _
  trace1 j x := piReduce_trace1 j (piCollect_unit _ fun f => pureFactorPost_unit (M f) (s f) _)

theorem jointPure_prob_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x)) :
    (jointPureStage M s).P = (jointQRStage K s).P := by
  funext x
  exact prod_congr rfl fun f _ => pureFactorProb_eq (M f) (s f) (K f) (hgram f) _

theorem jointPure_singleProb_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    (j : Fin r) :
    singleProb (jointPureStage M s) j = singleProb (jointQRStage K s) j := by
  funext u
  unfold singleProb
  simp_rw [jointPure_prob_eq M s K hgram]

theorem jointPure_condS_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    (j : Fin r) :
    (∑ x, (jointPureStage M s).P x *
      vonNeumann ((jointPureStage M s).B j x) ((jointPureStage M s).pos j x)) =
    ∑ x, (jointQRStage K s).P x *
      vonNeumann ((jointQRStage K s).B j x) ((jointQRStage K s).pos j x) := by
  have htr1 (t : PhaseState (Fin r)) : trState (reduceTo j (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t j
  refine sum_congr rfl fun x _ => ?_
  have hp : (jointPureStage M s).P x = (jointQRStage K s).P x :=
    congrFun (jointPure_prob_eq M s K hgram) x
  rw [hp]
  rcases ((jointQRStage K s).nn x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    have hpos_f (f : F) : 0 < stageProb (K f) (s f) (fun i => x i f) := by
      by_contra hle
      have hz : stageProb (K f) (s f) (fun i => x i f) = 0 :=
        le_antisymm (not_lt.mp hle) (stageProb_nn (K f) (s f) _)
      have hp0 : (jointQRStage K s).P x = 0 :=
        prod_eq_zero (mem_univ f) hz
      exact hpos.ne' hp0
    have hB1 : vonNeumann ((jointPureStage M s).B j x) ((jointPureStage M s).pos j x) =
        vonNeumann (piTensorDensity
          (fun f => piReduceTo j (pureFactorPost (M f) (s f) (fun i => x i f)))
          (fun f => piReduce_pos j _)) (piDensity_pos _ _) := by
      congr 1
      exact piCollect_reduce_eq j (fun f => pureFactorPost (M f) (s f) (fun i => x i f))
    have hB2 : vonNeumann ((jointQRStage K s).B j x) ((jointQRStage K s).pos j x) =
        vonNeumann (tensorDensity
          (fun f => reduceTo j (phaseKet (stageState (K f) (s f) (fun i => x i f))))
          (fun _ => reduce_pos j _)) (tensorDensity_pos _ _) := by
      congr 1
      exact collect_reduce_eq j _
    rw [hB1, hB2,
      piDensity_vonNeumann _ _ (fun f => piReduce_trace1 j (pureFactorPost_unit (M f) (s f) _)),
      tensorDensity_vonNeumann _ _ (fun _ => htr1 _)]
    exact sum_congr rfl fun f _ =>
      pureFactor_cond_vonNeumann (M f) (s f) (K f) (hgram f) j _ (hpos_f f)

theorem jointPure_singleOp_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    (j : Fin r) (u : ∀ f : F, X f j)
    (hpos : 0 < singleProb (jointQRStage K s) j u) :
    singleOp (jointPureStage M s) j u =
      piTensorDensity (fun f => pureSingleOp (M f) (s f) j (u f))
        (fun f => pureSingleOp_pos (M f) (s f) j (u f)) := by
  have hsp : singleProb (jointPureStage M s) j u = singleProb (jointQRStage K s) j u :=
    congrFun (jointPure_singleProb_eq M s K hgram j) u
  have hpos_f (f : F) : 0 < outProb (K f j) j (s f) (u f) := by
    by_contra hle
    have hz : outProb (K f j) j (s f) (u f) = 0 :=
      le_antisymm (not_lt.mp hle) (outProb_nn (K f j) j (s f) (u f))
    have hp0 : singleProb (jointQRStage K s) j u = 0 := by
      rw [jointQR_singleProb]
      exact prod_eq_zero (mem_univ f) hz
    exact hpos.ne' hp0
  unfold singleOp
  rw [sum_filter,
    ← (flipTupleEquiv (X := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i =>
        if x j = u then
          ((jointPureStage M s).P x : ℂ) • (jointPureStage M s).B j x
        else 0)]
  have hiff (y : ∀ f : F, ∀ i : Fin r, X f i) :
      ((flipTupleEquiv (X := X)).symm y j = u) ↔ ∀ f : F, y f j = u f :=
    funext_iff
  let w : ∀ f : F, (∀ i : Fin r, X f i) → ℝ :=
    fun f yf => if yf j = u f then pureFactorProb (M f) (s f) yf else 0
  have hterm (y : ∀ f : F, ∀ i : Fin r, X f i) :
      (if (flipTupleEquiv (X := X)).symm y j = u then
        ((jointPureStage M s).P ((flipTupleEquiv (X := X)).symm y) : ℂ) •
          (jointPureStage M s).B j ((flipTupleEquiv (X := X)).symm y)
      else 0) =
      (Complex.ofReal (∏ f : F, w f (y f))) •
        piTensorDensity (fun f => piReduceTo j (pureFactorPost (M f) (s f) (y f)))
          (fun _ => piReduce_pos j _) := by
    have hB : (jointPureStage M s).B j ((flipTupleEquiv (X := X)).symm y) =
        piTensorDensity (fun f => piReduceTo j (pureFactorPost (M f) (s f) (y f)))
          (fun _ => piReduce_pos j _) :=
      piCollect_reduce_eq j (fun f => pureFactorPost (M f) (s f) (y f))
    by_cases h : (flipTupleEquiv (X := X)).symm y j = u
    · have hall := (hiff y).mp h
      have hpw : (jointPureStage M s).P ((flipTupleEquiv (X := X)).symm y) =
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
        (w f yf : ℂ) • piReduceTo j (pureFactorPost (M f) (s f) yf)) =
      (outProb (K f j) j (s f) (u f) : ℂ) • pureSingleOp (M f) (s f) j (u f) := by
    have hsum_w : (∑ yf : ∀ i : Fin r, X f i,
        (w f yf : ℂ) • piReduceTo j (pureFactorPost (M f) (s f) yf)) =
        ∑ yf ∈ univ.filter (fun yf : ∀ i, X f i => yf j = u f),
          (pureFactorProb (M f) (s f) yf : ℂ) •
            piReduceTo j (pureFactorPost (M f) (s f) yf) := by
      rw [sum_filter]
      refine sum_congr rfl fun yf _ => ?_
      by_cases hyf : yf j = u f
      · simp [w, hyf]
      · dsimp only [w]
        rw [ite_eq_right hyf, ite_eq_right hyf, Complex.ofReal_zero]
        exact zero_smul ℂ (piReduceTo j (pureFactorPost (M f) (s f) yf))
    rw [hsum_w, pureFactor_single_sum]
    unfold pureSingleOp
    dsimp only
    have hp_f : (∑ yf ∈ univ.filter (fun yf : ∀ i, X f i => yf j = u f),
        pureFactorProb (M f) (s f) yf) = outProb (K f j) j (s f) (u f) := by
      simp_rw [pureFactorProb_eq (M f) (s f) (K f) (hgram f)]
      exact stage_single_prob (K f) (s f) j (u f)
    rw [hp_f, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hpos_f f).ne', Complex.ofReal_one, one_smul]
  have hts := piDensity_prod_sum w (fun f => outProb (K f j) j (s f) (u f))
    (fun f yf => piReduceTo j (pureFactorPost (M f) (s f) yf))
    (fun _ _ => piReduce_pos j _)
    (fun f => pureSingleOp (M f) (s f) j (u f))
    (fun f => pureSingleOp_pos (M f) (s f) j (u f)) hfac
  rw [hsp, hts, ← jointQR_singleProb K s j u, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

theorem jointPure_singleS_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    (j : Fin r) :
    (∑ u : ∀ f : F, X f j,
      singleProb (jointPureStage M s) j u *
        vonNeumann (singleOp (jointPureStage M s) j u) (singleOp_pos (jointPureStage M s) j u)) =
    ∑ u : ∀ f : F, X f j,
      singleProb (jointQRStage K s) j u *
        vonNeumann (singleOp (jointQRStage K s) j u) (singleOp_pos (jointQRStage K s) j u) := by
  have htr1 (t : PhaseState (Fin r)) : trState (reduceTo j (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t j
  refine sum_congr rfl fun u _ => ?_
  have hsp : singleProb (jointPureStage M s) j u = singleProb (jointQRStage K s) j u :=
    congrFun (jointPure_singleProb_eq M s K hgram j) u
  rw [hsp]
  have hsp_nn : 0 ≤ singleProb (jointQRStage K s) j u :=
    sum_nonneg fun x _ => (jointQRStage K s).nn x
  rcases hsp_nn.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    have hpos_f (f : F) : 0 < outProb (K f j) j (s f) (u f) := by
      by_contra hle
      have hz : outProb (K f j) j (s f) (u f) = 0 :=
        le_antisymm (not_lt.mp hle) (outProb_nn (K f j) j (s f) (u f))
      have hp0 : singleProb (jointQRStage K s) j u = 0 := by
        rw [jointQR_singleProb]
        exact prod_eq_zero (mem_univ f) hz
      exact hpos.ne' hp0
    have hvn1 : vonNeumann (singleOp (jointPureStage M s) j u)
        (singleOp_pos (jointPureStage M s) j u) =
        vonNeumann (piTensorDensity (fun f => pureSingleOp (M f) (s f) j (u f))
          (fun f => pureSingleOp_pos (M f) (s f) j (u f))) (piDensity_pos _ _) := by
      congr 1
      exact jointPure_singleOp_eq M s K hgram j u hpos
    have hvn2 : vonNeumann (singleOp (jointQRStage K s) j u)
        (singleOp_pos (jointQRStage K s) j u) =
        vonNeumann (tensorDensity
          (fun f => reduceTo j (phaseKet (advance (K f j) j (s f) (u f))))
          (fun _ => reduce_pos j _)) (tensorDensity_pos _ _) := by
      congr 1
      exact jointQR_singleOp K s j u hpos
    rw [hvn1, hvn2,
      piDensity_vonNeumann _ _ (fun f =>
        pureSingleOp_trace1 (M f) (s f) (K f) (hgram f) j (u f) (hpos_f f)),
      tensorDensity_vonNeumann _ _ (fun _ => htr1 _)]
    exact sum_congr rfl fun f _ =>
      pureSingleOp_vonNeumann (M f) (s f) (K f) (hgram f) j (u f) (hpos_f f)

theorem jointPure_condSW_complement_eq (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    (j : Fin r) :
    condSW (jointPureStage M s) j (univ.erase j) =
      condSW (jointQRStage K s) j (univ.erase j) := by
  rw [condSW_complement, condSW_complement,
    jointPure_condS_eq M s K hgram j,
    jointPure_singleS_eq M s K hgram j,
    jointPure_prob_eq M s K hgram,
    jointPure_singleProb_eq M s K hgram j]

theorem joint_pure_flow (K : ∀ f i, QR (X f i))
    (hgram : ∀ f i x, (adjoint ((M f i).K x)).comp ((M f i).K x) =
      (adjoint (triangular (K f i).toTri x)).comp (triangular (K f i).toTri x))
    {R : Fin r → ℝ} (hR : SWFeasible (jointPureStage M s) R) :
    Flow univ (∑ f : F, evalAt (s f).a) (∑ f : F, stageColl (K f) (s f))
      (shannon (jointPureStage M s).P - ∑ i, R i) := by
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
        ((jointPure_condSW_complement_eq M s K hgram j).symm.trans_le
          (hR j (univ.erase j) (Subset.refl _)))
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
  rwa [hw_in, hw_out, ← jointQR_shannon K s, ← jointPure_prob_eq M s K hgram] at hfl

end JointPureStage
end
end S7
