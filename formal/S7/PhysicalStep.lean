module

public import S7.PhysicalFactors
public import S7.StageOptimum

@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section PhysStagePotentialBound

theorem liftInl_adjoint_comp {D : Type} [Fintype D] :
    (adjoint (liftInl (D := D)).toContinuousLinearMap).comp
      (liftInl (D := D)).toContinuousLinearMap = 1 :=
  isometry_adjoint_comp (liftInl (D := D)).toContinuousLinearMap
    (fun v => congrArg (· ^ 2) ((liftInl (D := D)).norm_map v))

theorem physStage_lift_post_eq {r : ℕ} (φ : PhysFactor r) {s : PhaseState (Fin r)}
    (W : ∀ i, Qubit →L[ℂ] Register (φ.D i))
    (hψ : φ.ψ = piTensorOp W (phaseKet s))
    (hW : ∀ i v, ‖W i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {X E : Fin r → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (M : ∀ i, Channel (X i) (Register (φ.D i)) (E i))
    (y : ∀ i, X i) (hpos : 0 < physProb φ M y) :
    pureFactorPost (fun i => liftPureChannel (W i) (hW i) (M i)) s (fun i => some (y i)) =
      piTensorOp (fun i => toRegOp (liftInl (D := BasisIdx (E i))).toContinuousLinearMap)
        ((physPost φ M y).ψ) := by
  have hp_f : pureFactorProb (fun i => liftPureChannel (W i) (hW i) (M i)) s (fun i => some (y i)) =
      physProb φ M y :=
    liftPure_some_prob φ W hψ hW M y
  unfold pureFactorPost
  change (if pureFactorProb (fun i => liftPureChannel (W i) (hW i) (M i)) s (fun i => some (y i)) = 0
      then _ else _) =
    piTensorOp (fun i => toRegOp (liftInl (D := BasisIdx (E i))).toContinuousLinearMap)
      (if physProb φ M y = 0 then _ else _)
  rw [hp_f, ite_eq_right hpos.ne', ite_eq_right hpos.ne', map_smul]
  congr 1
  unfold pureFactorRaw physRaw
  rw [hψ]
  let Jf : ∀ i : Fin r, Register (BasisIdx (E i)) →L[ℂ]
      Register (BasisIdx (Register (BasisIdx (E i) ⊕ Bit))) :=
    fun _ => toRegOp liftInl.toContinuousLinearMap
  have hML_rfl : (fun i => toRegOp ((liftPureChannel (W i) (hW i) (M i)).K (some (y i)))) =
      (fun i => (Jf i).comp ((toRegOp ((M i).K (y i))).comp (W i))) := rfl
  rw [hML_rfl]
  have hc3 := congrArg (fun T => T (phaseKet s))
    (piTensorOp_comp Jf (fun i => (toRegOp ((M i).K (y i))).comp (W i)))
  have hc4 := congrArg (fun T => T (phaseKet s))
    (piTensorOp_comp (fun i => toRegOp ((M i).K (y i))) W)
  dsimp only [comp_apply] at hc3 hc4
  rw [← hc3, ← hc4]

theorem physStage_condS_eq {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (φ : F → PhysFactor r) (s : F → PhaseState (Fin r))
    (W : ∀ f i, Qubit →L[ℂ] Register ((φ f).D i))
    (hψ : ∀ f, (φ f).ψ = piTensorOp (W f) (phaseKet (s f)))
    (hW : ∀ f i v, ‖W f i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i))
    (j : Fin r) :
    let ML := fun f i => liftPureChannel (W f i) (hW f i) (M f i)
    (∑ z, (jointPureStage ML s).P z *
      vonNeumann ((jointPureStage ML s).B j z) ((jointPureStage ML s).pos j z)) =
    ∑ x, (physStage φ M).P x *
      vonNeumann ((physStage φ M).B j x) ((physStage φ M).pos j x) := by
  intro ML
  let embTuple : (∀ i : Fin r, ∀ f : F, X f i) ↪ (∀ i : Fin r, ∀ f : F, Option (X f i)) := {
    toFun := fun x i f => some (x i f)
    inj' := fun x₁ x₂ h => funext fun i => funext fun f =>
      Option.some.inj (congrFun (congrFun h i) f) }
  have hP_emb (x : ∀ i : Fin r, ∀ f : F, X f i) :
      (jointPureStage ML s).P (embTuple x) = (physStage φ M).P x :=
    prod_congr rfl fun f _ => liftPure_some_prob (φ f) (W f) (hψ f) (hW f) (M f) _
  have hP_out (z : ∀ i : Fin r, ∀ f : F, Option (X f i)) (hz : z ∉ univ.map embTuple) :
      (jointPureStage ML s).P z = 0 := by
    have hnone : ∃ f : F, ∃ i : Fin r, z i f = none := by
      by_contra hall; push Not at hall
      choose x hx using fun f i => Option.ne_none_iff_exists'.mp (hall f i)
      exact hz (mem_map.mpr ⟨fun i f => x f i, mem_univ _, funext fun i => funext fun f => (hx f i).symm⟩)
    obtain ⟨f₀, i₀, h0⟩ := hnone
    refine prod_eq_zero (mem_univ f₀) ?_
    unfold pureFactorProb
    have hunit_f : ‖piTensorOp (W f₀) (phaseKet (s f₀))‖ = 1 := by rw [← hψ f₀]; exact (φ f₀).unit
    rw [liftPure_none_raw_zero (W f₀) (hW f₀) (M f₀) (s f₀) hunit_f (fun i => z i f₀) h0,
      norm_zero, sq]; ring
  rw [← sum_subset (subset_univ (univ.map embTuple)) (fun z _ hz => by
    rw [hP_out z hz, zero_mul]), sum_map]
  refine sum_congr rfl fun x _ => ?_
  rw [hP_emb x]
  rcases ((physStage φ M).nn x).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · congr 1
    have hpos_f (f : F) : 0 < physProb (φ f) (M f) (fun i => x i f) := by
      by_contra hle
      have hz : physProb (φ f) (M f) (fun i => x i f) = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      exact hpos.ne' (prod_eq_zero (mem_univ f) hz)
    let ψ_post : ∀ f : F, PartySpace (Fin r) (fun i => BasisIdx (E f i)) :=
      fun f => (physPost (φ f) (M f) (fun i => x i f)).ψ
    have hB1 := vonNeumann_congr
      ((jointPureStage ML s).pos j (embTuple x)) (piDensity_pos _ _)
      (piCollect_reduce_eq j (fun f => pureFactorPost (ML f) (s f) (fun i => some (x i f))))
    have hB2 := vonNeumann_congr
      ((physStage φ M).pos j x) (piDensity_pos _ _)
      (piCollect_reduce_eq (D := fun f i => BasisIdx (E f i)) j ψ_post)
    rw [hB1, hB2,
      piDensity_vonNeumann _ _ (fun f => piReduce_trace1 j (pureFactorPost_unit (ML f) (s f) _)),
      piDensity_vonNeumann _ _ (fun f => piReduce_trace1 (α := fun i => BasisIdx (E f i)) j (x := ψ_post f) (physPost (φ f) (M f) (fun i => x i f)).unit)]
    refine sum_congr rfl fun f _ => ?_
    let Jf : ∀ i : Fin r, Register (BasisIdx (E f i)) →L[ℂ]
        Register (BasisIdx (Register (BasisIdx (E f i) ⊕ Bit))) :=
      fun _ => toRegOp liftInl.toContinuousLinearMap
    have hJf_iso : ∀ i : Fin r, (adjoint (Jf i)).comp (Jf i) = 1 := fun i => by
      dsimp only [Jf]; rw [toRegOp_gram]; exact liftInl_adjoint_comp
    have hpost_eq := physStage_lift_post_eq (φ f) (W f) (hψ f) (hW f) (M f) (fun i => x i f) (hpos_f f)
    rw [vonNeumann_congr (piReduce_pos j _) (piReduce_pos j _) (congrArg (piReduceTo j) hpost_eq)]
    exact piReduce_vonNeumann_iso j Jf hJf_iso (ψ_post f)

theorem physStage_singleS_eq {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (φ : F → PhysFactor r) (s : F → PhaseState (Fin r))
    (W : ∀ f i, Qubit →L[ℂ] Register ((φ f).D i))
    (hψ : ∀ f, (φ f).ψ = piTensorOp (W f) (phaseKet (s f)))
    (hW : ∀ f i v, ‖W f i v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i))
    (j : Fin r) :
    let ML := fun f i => liftPureChannel (W f i) (hW f i) (M f i)
    shannon (singleProb (jointPureStage ML s) j) = shannon (singleProb (physStage φ M) j) ∧
    (∑ v : ∀ f : F, Option (X f j),
      singleProb (jointPureStage ML s) j v *
        vonNeumann (singleOp (jointPureStage ML s) j v)
          (singleOp_pos (jointPureStage ML s) j v)) =
    ∑ u : ∀ f : F, X f j,
      singleProb (physStage φ M) j u *
        vonNeumann (singleOp (physStage φ M) j u)
          (singleOp_pos (physStage φ M) j u) := by
  intro ML
  let embTuple : (∀ i : Fin r, ∀ f : F, X f i) ↪ (∀ i : Fin r, ∀ f : F, Option (X f i)) := {
    toFun := fun x i f => some (x i f)
    inj' := fun x₁ x₂ h => funext fun i => funext fun f =>
      Option.some.inj (congrFun (congrFun h i) f) }
  have hP_emb (x : ∀ i : Fin r, ∀ f : F, X f i) :
      (jointPureStage ML s).P (embTuple x) = (physStage φ M).P x :=
    prod_congr rfl fun f _ => liftPure_some_prob (φ f) (W f) (hψ f) (hW f) (M f) _
  have hP_out (z : ∀ i : Fin r, ∀ f : F, Option (X f i)) (hz : z ∉ univ.map embTuple) :
      (jointPureStage ML s).P z = 0 := by
    have hnone : ∃ f : F, ∃ i : Fin r, z i f = none := by
      by_contra hall; push Not at hall
      choose x hx using fun f i => Option.ne_none_iff_exists'.mp (hall f i)
      exact hz (mem_map.mpr ⟨fun i f => x f i, mem_univ _, funext fun i => funext fun f => (hx f i).symm⟩)
    obtain ⟨f₀, i₀, h0⟩ := hnone
    refine prod_eq_zero (mem_univ f₀) ?_
    unfold pureFactorProb
    have hunit_f : ‖piTensorOp (W f₀) (phaseKet (s f₀))‖ = 1 := by rw [← hψ f₀]; exact (φ f₀).unit
    rw [liftPure_none_raw_zero (W f₀) (hW f₀) (M f₀) (s f₀) hunit_f (fun i => z i f₀) h0,
      norm_zero, sq]; ring
  let embU : (∀ f : F, X f j) ↪ (∀ f : F, Option (X f j)) := {
    toFun := fun u f => some (u f)
    inj' := fun u₁ u₂ h => funext fun f => Option.some.inj (congrFun h f) }
  have hsp_emb (u : ∀ f : F, X f j) :
      singleProb (jointPureStage ML s) j (embU u) = singleProb (physStage φ M) j u := by
    unfold singleProb
    have hsub_map :
        (univ.map embTuple).filter (fun z => z j = embU u) =
          (univ.filter (fun x : ∀ i, ∀ f, X f i => x j = u)).map embTuple := by
      ext z; simp only [mem_filter, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, rfl⟩, hj⟩
        exact ⟨x, funext fun f => Option.some.inj (congrFun hj f), rfl⟩
      · rintro ⟨x, rfl, rfl⟩; exact ⟨⟨x, rfl⟩, rfl⟩
    rw [← sum_subset (s₁ := (univ.map embTuple).filter (fun z => z j = embU u))
      (filter_subset_filter _ (subset_univ _))
      (fun z hzf hnz => hP_out z fun hm => hnz (mem_filter.mpr ⟨hm, (mem_filter.mp hzf).2⟩)),
      hsub_map, sum_map]
    exact sum_congr rfl fun x _ => hP_emb x
  have hsp_out (v : ∀ f : F, Option (X f j)) (hv : v ∉ univ.map embU) :
      singleProb (jointPureStage ML s) j v = 0 := by
    unfold singleProb
    refine sum_eq_zero fun z hz => hP_out z fun hzm => ?_
    rw [mem_map] at hzm; obtain ⟨x, _, rfl⟩ := hzm
    exact hv (mem_map.mpr ⟨x j, mem_univ _, (mem_filter.mp hz).2⟩)
  refine ⟨?_, ?_⟩
  · unfold shannon
    rw [← sum_subset (subset_univ (univ.map embU)) (fun v _ hv => by
      rw [hsp_out v hv, negMulLog_zero]), sum_map]
    exact sum_congr rfl fun u _ => by rw [hsp_emb u]
  · rw [← sum_subset (subset_univ (univ.map embU)) (fun v _ hv => by
      rw [hsp_out v hv, zero_mul]), sum_map]
    refine sum_congr rfl fun u _ => ?_
    rw [hsp_emb u]
    have hsp_nn : 0 ≤ singleProb (physStage φ M) j u := sum_nonneg fun x _ => (physStage φ M).nn x
    rcases hsp_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · congr 1
      let J : ∀ f : F, Register (BasisIdx (E f j)) →L[ℂ]
          Register (BasisIdx (Register (BasisIdx (E f j) ⊕ Bit))) :=
        fun _ => toRegOp liftInl.toContinuousLinearMap
      have hJ_iso : ∀ f : F, (adjoint (J f)).comp (J f) = 1 := fun f => by
        dsimp only [J]; rw [toRegOp_gram]; exact liftInl_adjoint_comp
      let JT : PartySpace F (fun f => BasisIdx (E f j)) →L[ℂ]
          PartySpace F (fun f => BasisIdx (Register (BasisIdx (E f j) ⊕ Bit))) :=
        piTensorOp J
      have hJT_iso : (adjoint JT).comp JT = 1 := by
        apply isometry_adjoint_comp
        intro w
        have hg : ∀ f : F, (adjoint (J f)).comp (J f) =
            (adjoint (1 : Register (BasisIdx (E f j)) →L[ℂ] Register (BasisIdx (E f j)))).comp
              (1 : Register (BasisIdx (E f j)) →L[ℂ] Register (BasisIdx (E f j))) := fun f => by
          rw [hJ_iso f, ContinuousLinearMap.adjoint_one]; rfl
        rw [piOp_norm_sq_eq_of_gram J (fun _ => 1) hg]
        have hid : piTensorOp (fun f : F =>
            (1 : Register (BasisIdx (E f j)) →L[ℂ] Register (BasisIdx (E f j)))) w = w := by
          ext d
          change (∑ a : ∀ f, BasisIdx (E f j), w a *
            ∏ f, (EuclideanSpace.single (a f) (1 : ℂ) : Register _) (d f)) = w d
          have hp (a) : (∏ f, (EuclideanSpace.single (a f) (1 : ℂ) : Register _) (d f)) =
              if a = d then 1 else 0 := by
            by_cases had : a = d
            · subst had; rw [ite_eq_left rfl]; exact prod_eq_one fun _ _ => by simp
            · obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp had
              rw [ite_eq_right had]; exact prod_eq_zero (mem_univ f₀) (by simp [Ne.symm hf₀])
          simp_rw [hp]; rw [sum_eq_single d]
          · simp
          · intro a _ ha; simp [ha]
          · simp
        rw [hid]
      have hop_sand :
          singleOp (jointPureStage ML s) j (embU u) =
            JT.comp ((singleOp (physStage φ M) j u).comp (adjoint JT)) := by
        unfold singleOp
        rw [hsp_emb u]
        have hsub_map :
            (univ.map embTuple).filter (fun z => z j = embU u) =
              (univ.filter (fun x : ∀ i, ∀ f, X f i => x j = u)).map embTuple := by
          ext z; simp only [mem_filter, mem_map, mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, rfl⟩, hj⟩
            exact ⟨x, funext fun f => Option.some.inj (congrFun hj f), rfl⟩
          · rintro ⟨x, rfl, rfl⟩; exact ⟨⟨x, rfl⟩, rfl⟩
        have hsum_filt :
            (∑ z ∈ univ.filter (fun z => z j = embU u),
              ((jointPureStage ML s).P z : ℂ) • (jointPureStage ML s).B j z) =
            ∑ x ∈ univ.filter (fun x : ∀ i, ∀ f, X f i => x j = u),
              ((physStage φ M).P x : ℂ) • (jointPureStage ML s).B j (embTuple x) := by
          rw [← sum_subset (s₁ := (univ.map embTuple).filter (fun z => z j = embU u))
            (filter_subset_filter _ (subset_univ _))
            (fun z hzf hnz => by
              rw [hP_out z fun hm => hnz (mem_filter.mpr ⟨hm, (mem_filter.mp hzf).2⟩),
                Complex.ofReal_zero]; exact zero_smul ℂ _),
            hsub_map, sum_map]
          exact sum_congr rfl fun x _ => by rw [hP_emb x]
        rw [hsum_filt]
        have hterm_B (x : ∀ i, ∀ f, X f i) :
            ((physStage φ M).P x : ℂ) • (jointPureStage ML s).B j (embTuple x) =
              ((physStage φ M).P x : ℂ) •
                (JT.comp (((physStage φ M).B j x).comp (adjoint JT))) := by
          rcases ((physStage φ M).nn x).eq_or_lt with h0x | hposx
          · rw [← h0x, Complex.ofReal_zero, zero_smul, zero_smul]
          · congr 1
            have hpos_f (f : F) : 0 < physProb (φ f) (M f) (fun i => x i f) := by
              by_contra hle
              have hz : physProb (φ f) (M f) (fun i => x i f) = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
              exact hposx.ne' (prod_eq_zero (mem_univ f) hz)
            let Jf (f : F) : ∀ i : Fin r, Register (BasisIdx (E f i)) →L[ℂ]
                Register (BasisIdx (Register (BasisIdx (E f i) ⊕ Bit))) :=
              fun _ => toRegOp liftInl.toContinuousLinearMap
            let ψ_post : ∀ f : F, PartySpace (Fin r) (fun i => BasisIdx (E f i)) :=
              fun f => (physPost (φ f) (M f) (fun i => x i f)).ψ
            have hpost_f (f : F) :
                pureFactorPost (ML f) (s f) (fun i => some (x i f)) =
                  piTensorOp (Jf f) (ψ_post f) :=
              physStage_lift_post_eq (φ f) (W f) (hψ f) (hW f) (M f) (fun i => x i f) (hpos_f f)
            change piReduceTo j (piCollectKet
                (fun f => pureFactorPost (ML f) (s f) (fun i => some (x i f)))) =
              JT.comp ((piReduceTo j (piCollectKet ψ_post)).comp (adjoint JT))
            simp_rw [hpost_f]
            let Jcol : ∀ i : Fin r,
                Register (∀ f : F, BasisIdx (E f i)) →L[ℂ]
                  Register (∀ f : F, BasisIdx (Register (BasisIdx (E f i) ⊕ Bit))) :=
              fun i => piTensorOp (fun f => Jf f i)
            have hcol_eq :
                piCollectKet (fun f => piTensorOp (Jf f) (ψ_post f)) =
                  piTensorOp Jcol (piCollectKet ψ_post) := by
              ext d
              change (∏ f : F, ∑ a : ∀ i, BasisIdx (E f i), ψ_post f a *
                  ∏ i : Fin r, Jf f i (EuclideanSpace.single (a i) 1) (d i f)) =
                ∑ ag : (∀ i, ∀ f, BasisIdx (E f i)),
                  (∏ f : F, ψ_post f (fun i => ag i f)) *
                    ∏ i : Fin r, piTensorOp (fun f => Jf f i) (EuclideanSpace.single (ag i) 1) (d i)
              have hJcol_single (i : Fin r) (agi : ∀ f, BasisIdx (E f i)) :
                  piTensorOp (fun f => Jf f i) (EuclideanSpace.single agi 1) (d i) =
                    ∏ f : F, Jf f i (EuclideanSpace.single (agi f) 1) (d i f) := by
                have hs : (EuclideanSpace.single agi (1 : ℂ) : Register _) =
                    piTensorKet (fun f => EuclideanSpace.single (agi f) 1) := by
                  ext af
                  by_cases haf : af = agi
                  · subst haf; simp only [PiLp.single_apply, ↓reduceIte]
                    exact (prod_eq_one fun _ _ => by simp).symm
                  · obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp haf
                    rw [PiLp.single_apply, ite_eq_right haf]
                    exact (prod_eq_zero (mem_univ f₀) (by simp [hf₀])).symm
                rw [hs, piOp_ket]; rfl
              simp_rw [hJcol_single]
              rw [← (piFlipEquiv (D := fun f i => BasisIdx (E f i))).symm.sum_comp, Fintype.prod_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [prod_mul_distrib, prod_comm (s := univ) (t := univ)
                (f := fun f i => Jf f i (EuclideanSpace.single (y f i) 1) (d i f))]; rfl

            have hJcol_iso (i : Fin r) : (adjoint (Jcol i)).comp (Jcol i) = 1 := by
              apply isometry_adjoint_comp
              intro w
              have hg : ∀ f : F, (adjoint (Jf f i)).comp (Jf f i) =
                  (adjoint (1 : Register (BasisIdx (E f i)) →L[ℂ] Register (BasisIdx (E f i)))).comp
                    (1 : Register (BasisIdx (E f i)) →L[ℂ] Register (BasisIdx (E f i))) := fun f => by
                dsimp only [Jf]; rw [toRegOp_gram, ContinuousLinearMap.adjoint_one]
                exact liftInl_adjoint_comp
              rw [piOp_norm_sq_eq_of_gram (fun f => Jf f i) (fun _ => 1) hg]
              have hid : piTensorOp (fun f : F =>
                  (1 : Register (BasisIdx (E f i)) →L[ℂ] Register (BasisIdx (E f i)))) w = w := by
                ext d
                change (∑ a : ∀ f, BasisIdx (E f i), w a *
                  ∏ f, (EuclideanSpace.single (a f) (1 : ℂ) : Register _) (d f)) = w d
                have hp (a) : (∏ f, (EuclideanSpace.single (a f) (1 : ℂ) : Register _) (d f)) =
                    if a = d then 1 else 0 := by
                  by_cases had : a = d
                  · subst had; rw [ite_eq_left rfl]; exact prod_eq_one fun _ _ => by simp
                  · obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp had
                    rw [ite_eq_right had]; exact prod_eq_zero (mem_univ f₀) (by simp [Ne.symm hf₀])
                simp_rw [hp]; rw [sum_eq_single d]
                · simp
                · intro a _ ha; simp [ha]
                · simp
              rw [hid]
            rw [hcol_eq]
            exact piReduce_piTensorOp_iso j Jcol (fun i _ => hJcol_iso i) _
        simp_rw [hterm_B]; ext w; simp [sum_apply]
      have hvn_s := vonNeumann_congr
        (singleOp_pos (jointPureStage ML s) j (embU u))
        (sandwich_nonneg JT (singleOp_pos (physStage φ M) j u)) hop_sand
      rw [hvn_s]
      have h1_id : (adjoint (1 : PartySpace F (fun f => BasisIdx (E f j)) →L[ℂ]
          PartySpace F (fun f => BasisIdx (E f j)))).comp
          (1 : PartySpace F (fun f => BasisIdx (E f j)) →L[ℂ]
            PartySpace F (fun f => BasisIdx (E f j))) = 1 := by
        rw [ContinuousLinearMap.adjoint_one]; rfl
      refine (gram_vonNeumann JT 1 (hJT_iso.trans h1_id.symm)
        (singleOp (physStage φ M) j u) (singleOp_pos (physStage φ M) j u)).trans
        (vonNeumann_congr _ _ ?_)
      ext w; simp [ContinuousLinearMap.adjoint_one]

theorem physStage_potential_step {F : Type} [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : 2 ≤ r)
    (φ : F → PhysFactor r) (s : F → PhaseState (Fin r))
    (hrep : ∀ f : F, WRepresentable (φ f) (s f))
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i)) :
    ∃ sNext : (∀ i : Fin r, ∀ f : F, X f i) → F → PhaseState (Fin r),
      (∀ x : (∀ i : Fin r, ∀ f : F, X f i),
        0 < (physStage φ M).P x →
          ∀ f : F, WRepresentable (physPost (φ f) (M f) (fun i => x i f)) (sNext x f)) ∧
      (∑ x : (∀ i : Fin r, ∀ f : F, X f i),
          (physStage φ M).P x * ∑ f : F, potential univ (sNext x f).a) ≤
        ∑ f : F, potential univ (s f).a ∧
      swOpt (physStage φ M) +
        (∑ x : (∀ i : Fin r, ∀ f : F, X f i),
          (physStage φ M).P x * ∑ f : F, potential univ (sNext x f).a) ≤
        ∑ f : F, potential univ (s f).a := by
  have hr_card : 2 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact hr
  choose W hψ hW using hrep
  let ML : ∀ f : F, ∀ i : Fin r,
      Channel (Option (X f i)) Qubit (Register (BasisIdx (E f i) ⊕ Bit)) :=
    fun f i => liftPureChannel (W f i) (hW f i) (M f i)
  let K : ∀ f : F, ∀ i : Fin r, QR (Option (X f i)) := chooseQR ML
  have hgram : ∀ f i z,
      (adjoint ((ML f i).K z)).comp ((ML f i).K z) =
      (adjoint (triangular (K f i).toTri z)).comp (triangular (K f i).toTri z) :=
    chooseQR_gram ML
  let sNext : (∀ i : Fin r, ∀ f : F, X f i) → F → PhaseState (Fin r) :=
    fun x f => stageState (K f) (s f) (fun i => some (x i f))
  have hrep_next : ∀ x : (∀ i : Fin r, ∀ f : F, X f i),
      0 < (physStage φ M).P x →
        ∀ f : F, WRepresentable (physPost (φ f) (M f) (fun i => x i f)) (sNext x f) := by
    intro x hpos f
    have hpf : 0 < physProb (φ f) (M f) (fun i => x i f) := by
      by_contra hle
      have hz : physProb (φ f) (M f) (fun i => x i f) = 0 :=
        le_antisymm (not_lt.mp hle) (sq_nonneg _)
      exact hpos.ne' (prod_eq_zero (mem_univ f) hz)
    exact physPost_representable (φ f) (W f) (hψ f) (hW f) (M f) (K f) (hgram f) _ hpf
  -- Relate factor expectations under physProb to stageColl (K f) (s f):
  have hprob_none (f : F) (z : ∀ i : Fin r, Option (X f i))
      (hnone : ∃ i, z i = none) :
      stageProb (K f) (s f) z = 0 := by
    obtain ⟨i₀, hi₀⟩ := hnone
    rw [← pureFactorProb_eq (ML f) (s f) (K f) (hgram f) z]
    unfold pureFactorProb
    have hunit_f : ‖piTensorOp (W f) (phaseKet (s f))‖ = 1 := by
      rw [← hψ f]; exact (φ f).unit
    rw [liftPure_none_raw_zero (W f) (hW f) (M f) (s f) hunit_f z hi₀, norm_zero, sq]
    ring
  have hprob_some (f : F) (yf : ∀ i : Fin r, X f i) :
      stageProb (K f) (s f) (fun i => some (yf i)) = physProb (φ f) (M f) yf := by
    rw [← pureFactorProb_eq (ML f) (s f) (K f) (hgram f),
      liftPure_some_prob (φ f) (W f) (hψ f) (hW f) (M f) yf]
  let embTuple : (∀ i : Fin r, ∀ f : F, X f i) ↪ (∀ i : Fin r, ∀ f : F, Option (X f i)) := {
    toFun := fun x i f => some (x i f)
    inj' := fun x₁ x₂ h => funext fun i => funext fun f =>
      Option.some.inj (congrFun (congrFun h i) f) }
  have hP_emb (x : ∀ i : Fin r, ∀ f : F, X f i) :
      (jointPureStage ML s).P (embTuple x) = (physStage φ M).P x := by
    change (∏ f : F, pureFactorProb (ML f) (s f) (fun i => some (x i f))) =
      ∏ f : F, physProb (φ f) (M f) (fun i => x i f)
    exact prod_congr rfl fun f _ => liftPure_some_prob (φ f) (W f) (hψ f) (hW f) (M f) _
  have hP_out (z : ∀ i : Fin r, ∀ f : F, Option (X f i))
      (hz : z ∉ univ.map embTuple) :
      (jointPureStage ML s).P z = 0 := by
    have hnone : ∃ f : F, ∃ i : Fin r, z i f = none := by
      by_contra hall
      push Not at hall
      have hsome : ∀ f i, ∃ v : X f i, z i f = some v := fun f i =>
        Option.ne_none_iff_exists'.mp (hall f i)
      choose x hx using hsome
      apply hz
      rw [mem_map]
      exact ⟨fun i f => x f i, mem_univ _, funext fun i => funext fun f => (hx f i).symm⟩
    obtain ⟨f₀, i₀, h0⟩ := hnone
    rw [congrFun (jointPure_prob_eq ML s K hgram) z]
    exact prod_eq_zero (mem_univ f₀) (hprob_none f₀ (fun i => z i f₀) ⟨i₀, h0⟩)
  -- Expected future potential equality:
  have hpot_eq :
      (∑ x : (∀ i : Fin r, ∀ f : F, X f i),
        (physStage φ M).P x * ∑ f : F, potential univ (sNext x f).a) =
      (∑ f : F, stageColl (K f) (s f)) (potential univ) := by
    simp_rw [mul_sum]
    rw [sum_comm, Finset.sum_apply]
    refine sum_congr rfl fun f _ => ?_
    unfold stageColl mix evalAt
    -- Sum over x : ∀ i, ∀ f, X f i splits into physProb at f times 1 on other factors:
    rw [← (piFlipEquiv (D := X)).symm.sum_comp
      (fun x : ∀ i, ∀ f, X f i =>
        (physStage φ M).P x * potential univ (sNext x f).a)]
    have hsplit (y : ∀ f' : F, ∀ i : Fin r, X f' i) :
        (physStage φ M).P ((piFlipEquiv (D := X)).symm y) *
          potential univ (sNext ((piFlipEquiv (D := X)).symm y) f).a =
        (physProb (φ f) (M f) (y f) *
          potential univ (stageState (K f) (s f) (fun i => some (y f i))).a) *
          ∏ f' ∈ univ.erase f, physProb (φ f') (M f') (y f') := by
      change (∏ f' : F, physProb (φ f') (M f') (y f')) *
        potential univ (stageState (K f) (s f) (fun i => some (y f i))).a = _
      rw [← mul_prod_erase univ (fun f' => physProb (φ f') (M f') (y f')) (mem_univ f)]
      ring
    simp_rw [hsplit]
    let splitF := splitFactorEquiv (fun f' : F => ∀ i : Fin r, X f' i) f
    rw [← splitF.sum_comp, Fintype.sum_prod_type]
    have hinner (yf : ∀ i : Fin r, X f i) :
        (∑ yrest : PiRest (fun f' : F => ∀ i : Fin r, X f' i) f,
          (physProb (φ f) (M f) (splitF (yf, yrest) f) *
            potential univ (stageState (K f) (s f) (fun i => some (splitF (yf, yrest) f i))).a) *
            ∏ f' ∈ univ.erase f, physProb (φ f') (M f') (splitF (yf, yrest) f')) =
        physProb (φ f) (M f) yf *
          potential univ (stageState (K f) (s f) (fun i => some (yf i))).a := by
      have h1 (yrest : PiRest (fun f' : F => ∀ i : Fin r, X f' i) f) :
          splitF (yf, yrest) f = yf := by
        change (if h : f = f then cast _ yf else _) = yf
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        rfl
      have h2 (yrest : PiRest (fun f' : F => ∀ i : Fin r, X f' i) f)
          (f' : {f' : F // f' ≠ f}) :
          splitF (yf, yrest) f'.1 = yrest f' :=
        dite_eq_right_of_eq_false (eq_false f'.2)
      simp_rw [h1]
      rw [← mul_sum]
      have her : univ.erase f =
          (univ : Finset {f' : F // f' ≠ f}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext f'; simp
      have hprod_rest :
          (∑ yrest : PiRest (fun f' : F => ∀ i : Fin r, X f' i) f,
            ∏ f' ∈ univ.erase f, physProb (φ f') (M f') (splitF (yf, yrest) f')) = 1 := by
        simp_rw [her, prod_map, Function.Embedding.coeFn_mk, h2]
        rw [← Fintype.prod_sum (fun (f' : {f' : F // f' ≠ f}) y' =>
          physProb (φ f'.1) (M f'.1) y')]
        exact prod_eq_one fun f' _ => physProb_total (φ f'.1) (M f'.1)
      rw [hprod_rest, mul_one]
    simp_rw [hinner, ← hprob_some f]
    let embF : (∀ i : Fin r, X f i) ↪ (∀ i : Fin r, Option (X f i)) := {
      toFun := fun yf i => some (yf i)
      inj' := fun y₁ y₂ h => funext fun i => Option.some.inj (congrFun h i) }
    change (∑ yf, stageProb (K f) (s f) (embF yf) *
      potential univ (stageState (K f) (s f) (embF yf)).a) = _
    rw [← sum_map univ embF (fun z => stageProb (K f) (s f) z *
      potential univ (stageState (K f) (s f) z).a)]
    refine sum_subset (subset_univ _) fun z _ hnz => ?_
    have hnone : ∃ i, z i = none := by
      by_contra hall
      push Not at hall
      have hsome : ∀ i, ∃ v, z i = some v := fun i =>
        Option.ne_none_iff_exists'.mp (hall i)
      choose yf hyf using hsome
      exact hnz (mem_map.mpr ⟨yf, mem_univ yf, funext fun i => (hyf i).symm⟩)
    rw [hprob_none f z hnone, zero_mul]
  -- Announcement bound:
  have hann_fl : Flow univ (∑ f : F, evalAt (s f).a) (∑ f : F, stageColl (K f) (s f)) 0 := by
    have H := flow_sum univ (fun f => evalAt (s f).a) (fun f => stageColl (K f) (s f))
      (fun _ => 0) (fun f => Flow.announce (factor_trial (K f) (s f)))
    simpa only [sum_const_zero] using H
  have hann_bd : (∑ x, (physStage φ M).P x * ∑ f : F, potential univ (sNext x f).a) ≤
      ∑ f : F, potential univ (s f).a := by
    have hb := flow_bound (by simpa [card_univ] using hr_card) hann_fl
    rw [zero_add, ← hpot_eq] at hb
    refine hb.trans_eq ?_
    simp [Finset.sum_apply, evalAt]
  -- Also prove SWFeasible transfers from physStage φ M to jointPureStage ML s!
  have hsh_eq : shannon (jointPureStage ML s).P = shannon (physStage φ M).P := by
    unfold shannon
    rw [← sum_subset (subset_univ (univ.map embTuple)) (fun z _ hz => by
      rw [hP_out z hz, negMulLog_zero]), sum_map]
    exact sum_congr rfl fun x _ => by rw [hP_emb x]
  have hcondSW_eq (j : Fin r) :
      condSW (jointPureStage ML s) j (univ.erase j) =
        condSW (physStage φ M) j (univ.erase j) := by
    rw [condSW_complement, condSW_complement, hsh_eq]
    have hcondS := physStage_condS_eq φ s W hψ hW M j
    obtain ⟨hsh_u, hsingleS⟩ := physStage_singleS_eq φ s W hψ hW M j
    rw [hcondS, hsh_u, hsingleS]
  refine ⟨sNext, hrep_next, hann_bd, ?_⟩
  have hle_all : ∀ R : Fin r → ℝ, SWFeasible (physStage φ M) R →
      shannon (physStage φ M).P - ∑ i, R i ≤
        (∑ f : F, potential univ (s f).a) -
          ∑ x, (physStage φ M).P x * ∑ f : F, potential univ (sNext x f).a := by
    intro R hR
    have hfl : Flow univ (∑ f : F, evalAt (s f).a) (∑ f : F, stageColl (K f) (s f))
        (shannon (jointPureStage ML s).P - ∑ i, R i) := by
      have hw_in : mix (fun _ : F => (1 : ℝ)) (fun f => evalAt (s f).a) =
          ∑ f : F, evalAt (s f).a := by
        funext g; simp [mix, Finset.sum_apply]
      have hw_out : mix (fun _ : F => (1 : ℝ)) (fun f => stageColl (K f) (s f)) =
          ∑ f : F, stageColl (K f) (s f) := by
        funext g; simp [mix, Finset.sum_apply]
      have hpr := records_program (w := fun _ : F => (1 : ℝ))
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
            ((jointPure_condSW_complement_eq ML s K hgram j).symm.trans_le
              ((hcondSW_eq j).trans_le (hR j (univ.erase j) (Subset.refl _))))
          have hsh_u : shannon (singleProb (jointQRStage K s) j) =
              ∑ f : F, shannon (outProb (K f j) j (s f)) := by
            unfold shannon
            simp_rw [jointQR_singleProb K s j]
            exact shannon_prod (fun f => outProb (K f j) j (s f))
              (fun f => outProb_total (K f j) j (s f))
          have hss : (∑ u, singleProb (jointQRStage K s) j u *
              vonNeumann (singleOp (jointQRStage K s) j u)
                (singleOp_pos (jointQRStage K s) j u)) =
              ∑ f : F, factorSingleS (K f) (s f) j := by
            convert jointQR_singleS K s j
          rw [jointQR_shannon, jointQR_condS, hsh_u, hss] at hcomp
          simp only [one_mul, mix]
          linarith)
      simp only [one_mul] at hpr
      rwa [hw_in, hw_out, ← jointQR_shannon K s, ← jointPure_prob_eq ML s K hgram] at hpr
    have hb := flow_bound (by simpa [card_univ] using hr_card) hfl
    rw [hsh_eq, ← hpot_eq] at hb
    have hpot_in : (∑ f : F, evalAt (s f).a) (potential univ) =
        ∑ f : F, potential univ (s f).a := by
      simp [Finset.sum_apply, evalAt]
    rw [hpot_in] at hb
    linarith
  have hsup := swOpt_le_of_forall (physStage φ M) hle_all
  linarith

end PhysStagePotentialBound

end
end S7
