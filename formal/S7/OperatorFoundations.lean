module

public import S7.PureRecursion

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section OperatorFoundations

theorem f_strictMono : StrictMonoOn f (Set.Icc (0 : ℝ) (1 / 4)) := by
  intro x hx y hy hxy
  apply div_lt_div_of_pos_right _ log_two_pos
  apply Real.binEntropy_strictMonoOn (root_mem hx) (root_mem hy)
  unfold smallRoot
  have hsq : √(1 - 4 * y) < √(1 - 4 * x) :=
    Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith)
  linarith

theorem piTensorOp_comp {ι : Type} [Fintype ι] [DecidableEq ι]
    {α β γ : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    [∀ i, Fintype (γ i)]
    (L₂ : ∀ i, Register (β i) →L[ℂ] Register (γ i))
    (L₁ : ∀ i, Register (α i) →L[ℂ] Register (β i)) :
    (piTensorOp L₂).comp (piTensorOp L₁) = piTensorOp (fun i => (L₂ i).comp (L₁ i)) := by
  apply ContinuousLinearMap.ext
  intro x
  ext d
  change (∑ b : ∀ i, β i,
      (∑ a : ∀ i, α i, x a * ∏ i, L₁ i (EuclideanSpace.single (a i) 1) (b i)) *
        ∏ i, L₂ i (EuclideanSpace.single (b i) 1) (d i)) =
    ∑ a : ∀ i, α i, x a * ∏ i, L₂ i (L₁ i (EuclideanSpace.single (a i) 1)) (d i)
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i bi =>
    L₁ i (EuclideanSpace.single (a i) 1) bi * L₂ i (EuclideanSpace.single bi 1) (d i))]
  refine prod_congr rfl fun i _ => ?_
  let v := L₁ i (EuclideanSpace.single (a i) 1)
  have hv : v = ∑ bi : β i, (v bi) • (EuclideanSpace.single bi (1 : ℂ) : Register (β i)) := by
    ext bi
    rw [blocks_sum_apply, sum_eq_single bi]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
    · simp
  change (∑ bi : β i, v bi * L₂ i (EuclideanSpace.single bi 1) (d i)) = L₂ i v (d i)
  conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]
  rw [blocks_sum_apply]
  refine sum_congr rfl fun bi _ => ?_
  simp

theorem piReduce_piTensorOp_formula_gen {ι : Type} [Fintype ι] [DecidableEq ι]
    {α D : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (D i)]
    (j : ι) (L : ∀ i, Register (α i) →L[ℂ] Register (D i)) (ψ : PartySpace ι α)
    (u v : Register (D j)) :
    ⟪u, piReduceTo j (piTensorOp L ψ) v⟫_ℂ =
      ∑ b : ∀ i, α i, ∑ b' : ∀ i, α i,
        (conj (ψ b) * ψ b') *
          (⟪EuclideanSpace.single (b j) 1, adjoint (L j) v⟫_ℂ *
            ⟪adjoint (L j) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
          ∏ i : {i : ι // i ≠ j},
            ⟪EuclideanSpace.single (b i.1) 1,
              ((adjoint (L i.1)).comp (L i.1)) (EuclideanSpace.single (b' i.1) 1)⟫_ℂ := by
  rw [piReduce_inner]
  let w : PiRest D j → Register (α j) := fun z =>
    ∑ b : ∀ i, α i,
      (ψ b * ∏ i : {i : ι // i ≠ j},
        L i.1 (EuclideanSpace.single (b i.1) 1) (z i)) •
        (EuclideanSpace.single (b j) (1 : ℂ) : Register (α j))
  have hslice (z : PiRest D j) :
      piSlice j (piTensorOp L ψ) z = L j (w z) := by
    ext dj
    dsimp only [w]
    rw [map_sum]
    simp_rw [map_smul]
    rw [blocks_sum_apply]
    change (∑ b : ∀ i, α i, ψ b *
        ∏ i : ι, L i (EuclideanSpace.single (b i) 1)
          (splitFactorEquiv D j (dj, z) i)) =
      ∑ b : ∀ i, α i,
        ((ψ b * ∏ i : {i : ι // i ≠ j},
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
    have hrest : (∏ x : {i : ι // i ≠ j},
        L (optionEraseEquiv j (some x))
          (EuclideanSpace.single (b (optionEraseEquiv j (some x))) 1)
          (splitFactorEquiv D j (dj, z) (optionEraseEquiv j (some x)))) =
        ∏ i : {i : ι // i ≠ j}, L i.1 (EuclideanSpace.single (b i.1) 1) (z i) := by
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
        ∑ b : ∀ i, α i, ∑ b' : ∀ i, α i,
          (conj (ψ b) * ψ b') *
            (⟪EuclideanSpace.single (b j) 1, adjoint (L j) v⟫_ℂ *
              ⟪adjoint (L j) u, EuclideanSpace.single (b' j) 1⟫_ℂ) *
            ∏ i : {i : ι // i ≠ j},
              ⟪L i.1 (EuclideanSpace.single (b i.1) 1) (z i),
                L i.1 (EuclideanSpace.single (b' i.1) 1) (z i)⟫_ℂ := by
    dsimp only [w]
    rw [sum_inner, inner_sum, Finset.sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [map_mul, map_prod, RCLike.inner_apply]
    have hp : (∏ i : {i : ι // i ≠ j},
        L i.1 (EuclideanSpace.single (b' i.1) 1) (z i)) *
        (∏ i : {i : ι // i ≠ j},
          conj (L i.1 (EuclideanSpace.single (b i.1) 1) (z i))) =
        ∏ i : {i : ι // i ≠ j},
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
  rw [← mul_sum, ← Fintype.prod_sum (fun (i : {i : ι // i ≠ j}) zi =>
    ⟪L i.1 (EuclideanSpace.single (b i.1) 1) zi,
      L i.1 (EuclideanSpace.single (b' i.1) 1) zi⟫_ℂ)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [comp_apply, adjoint_inner_right, PiLp.inner_apply]

theorem piReduce_piTensorOp_iso {ι : Type} [Fintype ι] [DecidableEq ι]
    {α D : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (D i)]
    (j : ι) (L : ∀ i, Register (α i) →L[ℂ] Register (D i))
    (hiso : ∀ i, i ≠ j → (adjoint (L i)).comp (L i) = 1)
    (ψ : PartySpace ι α) :
    piReduceTo j (piTensorOp L ψ) =
      (L j).comp ((piReduceTo j ψ).comp (adjoint (L j))) := by
  have hid : piTensorOp (fun _ : ι => (1 : Register _ →L[ℂ] Register _)) ψ = ψ := by
    ext d
    change (∑ b : ∀ i, α i, ψ b *
      ∏ i : ι, (EuclideanSpace.single (b i) (1 : ℂ) : Register (α i)) (d i)) = ψ d
    have hprod (b : ∀ i, α i) :
        (∏ i : ι, (EuclideanSpace.single (b i) (1 : ℂ) : Register (α i)) (d i)) =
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
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [piReduce_piTensorOp_formula_gen j L ψ u v]
  change _ = ⟪u, L j (piReduceTo j ψ (adjoint (L j) v))⟫_ℂ
  rw [← adjoint_inner_left]
  conv_rhs => rw [← hid]
  rw [piReduce_piTensorOp_formula_gen j
    (fun i : ι => (1 : Register (α i) →L[ℂ] Register (α i))) ψ
    (adjoint (L j) u) (adjoint (L j) v)]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  rw [ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_apply_eq_self]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [hiso i.1 i.2, ContinuousLinearMap.adjoint_one]
  rfl

theorem vonNeumann_congr {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A = B) :
    vonNeumann A hA = vonNeumann B hB := by
  subst h; rfl

theorem isometry_adjoint_comp {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
    (L : E →L[ℂ] F) (h : ∀ x : E, ‖L x‖ ^ 2 = ‖x‖ ^ 2) :
    (adjoint L).comp L = 1 := by
  have hc := complete_of_norms (T := Unit) (fun _ => L) (fun x => by
    rw [Fintype.sum_unique]; exact h x)
  rwa [Fintype.sum_unique] at hc

theorem linearIsometry_adjoint_comp {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
    (U : E →ₗᵢ[ℂ] F) :
    (adjoint U.toContinuousLinearMap).comp U.toContinuousLinearMap = 1 :=
  isometry_adjoint_comp U.toContinuousLinearMap fun x => congrArg (· ^ 2) (U.norm_map x)

def regEquiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    Register α ≃ₗᵢ[ℂ] Register β where
  toFun x := WithLp.toLp 2 (fun b => x (e.symm b))
  invFun y := WithLp.toLp 2 (fun a => y (e a))
  left_inv x := by ext a; simp
  right_inv y := by ext b; simp
  map_add' x y := by ext b; rfl
  map_smul' c x := by ext b; rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact e.symm.sum_comp (fun a => ‖x a‖ ^ 2)

theorem piReduce_vonNeumann_iso {ι : Type} [Fintype ι] [DecidableEq ι]
    {α D : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (D i)]
    (j : ι) (L : ∀ i, Register (α i) →L[ℂ] Register (D i))
    (hiso : ∀ i, (adjoint (L i)).comp (L i) = 1)
    (ψ : PartySpace ι α) :
    vonNeumann (piReduceTo j (piTensorOp L ψ)) (piReduce_pos j _) =
      vonNeumann (piReduceTo j ψ) (piReduce_pos j ψ) := by
  have hop := piReduce_piTensorOp_iso j L (fun i _ => hiso i) ψ
  have hvn := vonNeumann_congr (piReduce_pos j _) (sandwich_nonneg (L j) (piReduce_pos j ψ)) hop
  rw [hvn]
  have h1 : (adjoint (1 : Register (α j) →L[ℂ] Register (α j))).comp
      (1 : Register (α j) →L[ℂ] Register (α j)) = 1 := by
    rw [ContinuousLinearMap.adjoint_one]
    rfl
  have hg := gram_vonNeumann (L j) (1 : Register (α j) →L[ℂ] Register (α j))
    ((hiso j).trans h1.symm) (piReduceTo j ψ) (piReduce_pos j ψ)
  refine hg.trans (vonNeumann_congr _ _ ?_)
  ext w
  simp [ContinuousLinearMap.adjoint_one]

end OperatorFoundations

end
end S7
