module

public import S7.Histories

/-! Attainability in the finite history model. A coherent decrease followed
by a branch-dependent phase correction implements each step of a schedule.
Combining this construction with the upper bound for HistoryTree gives the
symmetric and permutation-orbit suprema. -/
@[expose] public section
namespace S7
open Finset Real Equiv ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

section HistoryTreeAttainability

def phaseResetIso {r : ℕ} (i₀ : Fin r) (z : ℂ) (q : Fin r) : Qubit →ₗᵢ[ℂ] Qubit :=
  (diagUnit
    (fun b : Bit =>
      (if q = i₀ then (phasor z)⁻¹ else 1) * gate (phasor z) b)
    (fun b => by
      rw [norm_mul]
      split
      · rw [norm_inv, phasor_unit, inv_one, one_mul, gate_unit]
      · rw [norm_one, one_mul, gate_unit])).toLinearIsometry

theorem phaseReset_phaseKet {r : ℕ} (hr : 2 ≤ r) (i₀ : Fin r)
    (t : PhaseState (Fin r)) :
    piTensorOp (fun q => (phaseResetIso i₀ t.z q).toContinuousLinearMap) (phaseKet t) =
      psi t.a := by
  have hne_exists : ∃ j : Fin r, j ≠ i₀ := by
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.erase i₀).card by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega)
    exact ⟨j, (mem_erase.mp hj).1⟩
  ext d
  change (∑ b : Fin r → Bit, phaseKet t b *
      ∏ q : Fin r, (phaseResetIso i₀ t.z q).toContinuousLinearMap
        (EuclideanSpace.single (b q) 1) (d q)) =
    psi t.a d
  have hdiag (b : Fin r → Bit) :
      (∏ q : Fin r, (phaseResetIso i₀ t.z q).toContinuousLinearMap
        (EuclideanSpace.single (b q) 1) (d q)) =
      if b = d then
        ∏ q : Fin r, ((if q = i₀ then (phasor t.z)⁻¹ else 1) * gate (phasor t.z) (d q))
      else 0 := by
    by_cases hbd : b = d
    · subst hbd
      rw [ite_eq_left rfl]
      refine prod_congr rfl fun q _ => ?_
      change ((if q = i₀ then (phasor t.z)⁻¹ else 1) * gate (phasor t.z) (b q)) *
        (EuclideanSpace.single (b q) (1 : ℂ) : Qubit) (b q) = _
      simp
    · obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hbd
      rw [ite_eq_right hbd]
      refine prod_eq_zero (mem_univ q₀) ?_
      change ((if q₀ = i₀ then (phasor t.z)⁻¹ else 1) * gate (phasor t.z) (d q₀)) *
        (EuclideanSpace.single (b q₀) (1 : ℂ) : Qubit) (d q₀) = 0
      simp [Ne.symm hq₀]
  simp_rw [hdiag]
  rw [sum_eq_single d]
  · rw [ite_eq_left rfl]
    by_cases hd0 : d = 0
    · subst hd0
      have hpr : (∏ q : Fin r,
          ((if q = i₀ then (phasor t.z)⁻¹ else 1) * gate (phasor t.z) 0)) =
          (phasor t.z)⁻¹ := by
        simp only [gate, ↓reduceIte, mul_one]
        rw [← mul_prod_erase univ _ (mem_univ i₀), ite_eq_left rfl]
        have her : (∏ q ∈ univ.erase i₀, if q = i₀ then (phasor t.z)⁻¹ else (1 : ℂ)) = 1 :=
          prod_eq_one fun q hq => ite_eq_right (mem_erase.mp hq).1
        rw [her, mul_one]
      have hv : ‖t.z‖ = √(1 - ∑ q, t.a q) := by
        rw [← Real.sqrt_sq (norm_nonneg t.z), t.norm]
      simp only [Pi.zero_apply, hpr, phaseKet, w_vac, psi]
      rw [mul_comm, phasor_apply, hv]
    · by_cases hdexc : ∃ m : Fin r, d = excited m
      · obtain ⟨m, rfl⟩ := hdexc
        have hpr : (∏ q : Fin r,
            ((if q = i₀ then (phasor t.z)⁻¹ else 1) * gate (phasor t.z) (excited m q))) = 1 := by
          rw [prod_mul_distrib]
          have hp1 : (∏ q : Fin r, if q = i₀ then (phasor t.z)⁻¹ else (1 : ℂ)) =
              (phasor t.z)⁻¹ := by
            rw [← mul_prod_erase univ _ (mem_univ i₀), ite_eq_left rfl,
              prod_eq_one fun q hq => ite_eq_right (mem_erase.mp hq).1, mul_one]
          have hp2 : (∏ q : Fin r, gate (phasor t.z) (excited m q)) = phasor t.z := by
            rw [← mul_prod_erase univ _ (mem_univ m)]
            have hm1 : gate (phasor t.z) (excited m m) = phasor t.z := by
              simp [excited, gate]
            have hm0 : (∏ q ∈ univ.erase m, gate (phasor t.z) (excited m q)) = 1 :=
              prod_eq_one fun q hq => by
                simp [excited, Pi.single_eq_of_ne (mem_erase.mp hq).1, gate]
            rw [hm1, hm0, mul_one]
          have hnz : phasor t.z ≠ 0 := norm_ne_zero_iff.mp (by simp [phasor_unit])
          rw [hp1, hp2, inv_mul_cancel₀ hnz]
        rw [hpr, mul_one]
        simp [phaseKet, psi, w_exc]
      · push Not at hdexc
        simp [phaseKet, psi, wKet, hd0, hdexc]
  · intro b _ hbd; rw [ite_eq_right hbd, mul_zero]
  · simp

def canonicalWFactor {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : PhysFactor r where
  D _ := BasisIdx Qubit
  fin _ := inferInstance
  dec _ := inferInstance
  ψ := piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi a)
  unit := (isoPhysFactor (wPhysFactor ha) (fun _ => LinearIsometry.id)).unit

theorem canonicalWFactor_ψ {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) :
    (canonicalWFactor ha).ψ =
      piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi a) := rfl

theorem physFactor_eq_sameD {r : ℕ} {D₀ : Fin r → Type}
    [hfin₀ : ∀ q, Fintype (D₀ q)] [hdec₀ : ∀ q, DecidableEq (D₀ q)]
    (ψ₁ ψ₂ : PartySpace (Fin r) D₀) (hu₁ : ‖ψ₁‖ = 1) (hu₂ : ‖ψ₂‖ = 1)
    (hψ : ψ₁ = ψ₂) :
    (⟨D₀, hfin₀, hdec₀, ψ₁, hu₁⟩ : PhysFactor r) =
      ⟨D₀, hfin₀, hdec₀, ψ₂, hu₂⟩ := by
  subst hψ
  rfl

theorem canonicalWFactor_congr {r : ℕ} {a₁ a₂ : Fin r → ℝ}
    (h₁ : Valid univ a₁) (h₂ : Valid univ a₂) (heq : a₁ = a₂) :
    canonicalWFactor h₁ = canonicalWFactor h₂ := by
  subst heq
  exact physFactor_eq_sameD _ _ _ _ rfl

def oneSenderCanon {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ} (hw : WeakMove i₀ a c) :
    ∀ q : Fin r, Channel (OneSenderOut i₀ q) (Register (BasisIdx Qubit)) Qubit :=
  fun q => afterEmbedding (toRegIso Qubit).symm.toLinearIsometry (oneSenderPure hw q)

theorem oneSenderCanon_raw_eq {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (yf : ∀ q : Fin r, OneSenderOut i₀ q) :
    physRaw (canonicalWFactor hw.ha) (oneSenderCanon hw) yf =
      pureFactorRaw (oneSenderPure hw) (startState hw.ha) yf := by
  change piTensorOp (fun q => toRegOp ((oneSenderCanon hw q).K (yf q)))
      (piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi a)) =
    piTensorOp (fun q => toRegOp ((oneSenderPure hw q).K (yf q))) (psi a)
  have hc := congrArg (fun T => T (psi a))
    (piTensorOp_comp (fun q => toRegOp ((oneSenderCanon hw q).K (yf q)))
      (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)))
  dsimp only [comp_apply] at hc
  rw [hc]
  refine congrArg (fun L => piTensorOp L (psi a)) (funext fun q => ?_)
  ext v
  dsimp only [oneSenderCanon, afterEmbedding, toRegOp, comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  simp

theorem oneSenderCanon_prob_eq {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (yf : ∀ q : Fin r, OneSenderOut i₀ q) :
    physProb (canonicalWFactor hw.ha) (oneSenderCanon hw) yf =
      stageProb (oneSenderQR hw) (startState hw.ha) yf := by
  unfold physProb
  rw [oneSenderCanon_raw_eq]
  exact pureFactorProb_eq (oneSenderPure hw) (startState hw.ha) (oneSenderQR hw)
    (fun _ _ => rfl) yf

theorem oneSenderCanon_post_eq {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (yf : ∀ q : Fin r, OneSenderOut i₀ q)
    (hpos : 0 < stageProb (oneSenderQR hw) (startState hw.ha) yf) :
    (physPost (canonicalWFactor hw.ha) (oneSenderCanon hw) yf).ψ =
      pureFactorPost (oneSenderPure hw) (startState hw.ha) yf := by
  have hp1 : physProb (canonicalWFactor hw.ha) (oneSenderCanon hw) yf =
      stageProb (oneSenderQR hw) (startState hw.ha) yf :=
    oneSenderCanon_prob_eq hw yf
  have hp2 : pureFactorProb (oneSenderPure hw) (startState hw.ha) yf =
      stageProb (oneSenderQR hw) (startState hw.ha) yf :=
    pureFactorProb_eq (oneSenderPure hw) (startState hw.ha) (oneSenderQR hw) (fun _ _ => rfl) yf
  have hl : (physPost (canonicalWFactor hw.ha) (oneSenderCanon hw) yf).ψ =
      (Complex.ofReal ((√(physProb (canonicalWFactor hw.ha) (oneSenderCanon hw) yf))⁻¹)) •
        physRaw (canonicalWFactor hw.ha) (oneSenderCanon hw) yf :=
    ite_eq_right (hp1 ▸ hpos.ne')
  have hr' : pureFactorPost (oneSenderPure hw) (startState hw.ha) yf =
      (Complex.ofReal ((√(pureFactorProb (oneSenderPure hw) (startState hw.ha) yf))⁻¹)) •
        pureFactorRaw (oneSenderPure hw) (startState hw.ha) yf :=
    ite_eq_right (hp2 ▸ hpos.ne')
  rw [hl, hr', hp1, hp2, oneSenderCanon_raw_eq]

theorem pureFactorPost_oneSenderPure_ket {r : ℕ} {i₀ : Fin r} {a c : Fin r → ℝ}
    (hw : WeakMove i₀ a c) (yf : ∀ q : Fin r, OneSenderOut i₀ q)
    (hpos : 0 < stageProb (oneSenderQR hw) (startState hw.ha) yf) :
    pureFactorPost (oneSenderPure hw) (startState hw.ha) yf =
      piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit))
        (phaseKet (stageState (oneSenderQR hw) (startState hw.ha) yf)) := by
  have hp : pureFactorProb (oneSenderPure hw) (startState hw.ha) yf =
      stageProb (oneSenderQR hw) (startState hw.ha) yf :=
    pureFactorProb_eq (oneSenderPure hw) (startState hw.ha) (oneSenderQR hw) (fun _ _ => rfl) yf
  unfold pureFactorPost
  rw [hp, ite_eq_right hpos.ne']
  unfold pureFactorRaw
  have hfn : (fun q => toRegOp ((oneSenderPure hw q).K (yf q))) =
      (fun q => (toRegOp (1 : Qubit →L[ℂ] Qubit)).comp
        (triangular (oneSenderQR hw q).toTri (yf q))) := by
    funext q; ext v; simp [toRegOp, oneSenderPure, triChannel]
  rw [hfn]
  have hc := congrArg (fun T => T (phaseKet (startState hw.ha)))
    (piTensorOp_comp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit))
      (fun q => triangular (oneSenderQR hw q).toTri (yf q)))
  dsimp only [comp_apply] at hc
  rw [← hc, stageOp_ket, map_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_smul]

theorem one_sender_historyTree_step {r : ℕ} (hr : 2 ≤ r)
    {I F U : Type} [Fintype I] [DecidableEq I]
    [Fintype F] [DecidableEq F] [Fintype U] [DecidableEq U]
    (e : (F ⊕ U) ≃ I)
    {i₀ : Fin r} {a c : I → Fin r → ℝ}
    (ha : ∀ i, Valid univ (a i)) (hc : ∀ i, Valid univ (c i))
    (hw : ∀ f : F, WeakMove i₀ (a (e (.inl f))) (c (e (.inl f))))
    (hfixed : ∀ u : U, c (e (.inr u)) = a (e (.inr u)))
    {g_step : ℝ}
    (hg : ∀ j : Fin r, j ≠ i₀ →
      g_step * log 2 ≤ ∑ f : F,
        (partyS univ (a (e (.inl f))) j - partyS univ (c (e (.inl f))) j))
    {g_rest : ℝ}
    (hcont : HistoryTree r (fun i => canonicalWFactor (hc i)) g_rest) :
    ∃ G : ℝ, g_step + g_rest ≤ G ∧
      HistoryTree r (fun i => canonicalWFactor (ha i)) G := by
  let φ_in : I → PhysFactor r := fun i => canonicalWFactor (ha i)
  let M : ∀ f : F, ∀ q : Fin r,
      Channel (OneSenderOut i₀ q) (Register ((φ_in (e (.inl f))).D q)) Qubit :=
    fun f => oneSenderCanon (hw f)
  let S := physStage (fun f => φ_in (e (.inl f))) M
  let MP : ∀ f : F, ∀ q : Fin r, Channel (OneSenderOut i₀ q) Qubit Qubit :=
    fun f => oneSenderPure (hw f)
  let sF : F → PhaseState (Fin r) := fun f => startState (hw f).ha
  let SP := jointPureStage MP sF
  have hP_eq : S.P = SP.P := by
    funext x
    refine prod_congr rfl fun f _ => ?_
    exact (oneSenderCanon_prob_eq (hw f) (fun q => x q f)).trans
      (pureFactorProb_eq (MP f) (sF f) (oneSenderQR (hw f)) (fun _ _ => rfl) (fun q => x q f)).symm
  have hB_eq (j : Fin r) (x : ∀ q : Fin r, ∀ f : F, OneSenderOut i₀ q)
      (hpos : 0 < S.P x) : S.B j x = SP.B j x := by
    have hpos_f (f : F) : 0 < stageProb (oneSenderQR (hw f)) (sF f) (fun q => x q f) := by
      by_contra hle
      have hz : stageProb (oneSenderQR (hw f)) (sF f) (fun q => x q f) = 0 :=
        le_antisymm (not_lt.mp hle) (stageProb_nn _ _ _)
      have hp0 : S.P x = 0 := by
        refine prod_eq_zero (mem_univ f) ?_
        exact (oneSenderCanon_prob_eq (hw f) (fun q => x q f)).trans hz
      exact hpos.ne' hp0
    change piReduceTo j (piCollectKet (fun f => (physPost (φ_in (e (.inl f))) (M f) (fun q => x q f)).ψ)) =
      piReduceTo j (piCollectKet (fun f => pureFactorPost (MP f) (sF f) (fun q => x q f)))
    congr 2
    funext f
    exact oneSenderCanon_post_eq (hw f) (fun q => x q f) (hpos_f f)
  have hr_card : 2 ≤ Fintype.card (Fin r) := by rw [Fintype.card_fin]; exact hr
  have hsub : ∀ k : Fin r, k ≠ i₀ → Subsingleton (F → OneSenderOut i₀ k) := fun k hk => by
    have := oneSenderOut_subsingleton i₀ hk
    infer_instance
  have hne_er : (univ.erase i₀).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega)
  have hsw_opt : g_step ≤ swOptBits S := by
    unfold swOptBits
    rw [le_div_iff₀ log_two_pos, one_sender_swOpt_eq S hr_card hsub]
    apply Finset.le_inf' hne_er
    intro j hj
    have hji : j ≠ i₀ := (mem_erase.mp hj).1
    have havg_eq : avgOp S j = avgOp SP j := by
      unfold avgOp
      refine sum_congr rfl fun x _ => ?_
      rcases (S.nn x).eq_or_lt with h0 | hpos
      · have h0' : SP.P x = 0 := by rw [← hP_eq, ← h0]
        rw [← h0, h0', Complex.ofReal_zero, zero_smul, zero_smul]
      · rw [hP_eq, hB_eq j x hpos]
    have hinfo_eq : senderInfo S j = senderInfo SP j := by
      unfold senderInfo
      rw [vonNeumann_congr (avgOp_pos S j) (avgOp_pos SP j) havg_eq]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rcases (S.nn x).eq_or_lt with h0 | hpos
      · have h0' : SP.P x = 0 := by rw [← hP_eq, ← h0]
        rw [← h0, h0', zero_mul, zero_mul]
      · rw [hP_eq, vonNeumann_congr (S.pos j x) (SP.pos j x) (hB_eq j x hpos)]
    have hinfo_SP : senderInfo SP j =
        ∑ f : F, (partyS univ (a (e (.inl f))) j - partyS univ (c (e (.inl f))) j) := by
      have := hsub j hji
      let u₀ : F → OneSenderOut i₀ j := fun _ => Classical.choice (oneSenderOut_nonempty i₀ j)
      have hfilt : univ.filter (fun x : ∀ q : Fin r, F → OneSenderOut i₀ q => x j = u₀) = univ := by
        ext x; simp [Subsingleton.elim (x j) u₀]
      have hsp1_pure : singleProb SP j u₀ = 1 := by
        unfold singleProb; rw [hfilt]; exact SP.total
      have hgram_MP : ∀ f q x,
          (adjoint ((MP f q).K x)).comp ((MP f q).K x) =
          (adjoint (triangular (oneSenderQR (hw f) q).toTri x)).comp
            (triangular (oneSenderQR (hw f) q).toTri x) := fun _ _ _ => rfl
      have hsp1_qr : singleProb (jointQRStage (fun f => oneSenderQR (hw f)) sF) j u₀ = 1 := by
        rw [← jointPure_singleProb_eq MP sF (fun f => oneSenderQR (hw f)) hgram_MP j]
        exact hsp1_pure
      have havg_u0 : avgOp SP j = singleOp SP j u₀ := by
        unfold avgOp singleOp
        rw [hsp1_pure, hfilt, inv_one, Complex.ofReal_one, one_smul]
      have hpos_f (f : F) : 0 < outProb (oneSenderQR (hw f) j) j (sF f) (u₀ f) := by
        have hop : outProb (oneSenderQR (hw f) j) j (sF f) (u₀ f) = 1 := by
          have htot := outProb_total (oneSenderQR (hw f) j) j (sF f)
          have := oneSenderOut_subsingleton i₀ hji
          rw [Fintype.sum_subsingleton _ (u₀ f)] at htot
          exact htot
        rw [hop]; exact zero_lt_one
      have hvn_avg : vonNeumann (avgOp SP j) (avgOp_pos SP j) =
          ∑ f : F, partyS univ (a (e (.inl f))) j := by
        have hop := jointPure_singleOp_eq MP sF (fun f => oneSenderQR (hw f)) hgram_MP j u₀
          (by rw [hsp1_qr]; exact zero_lt_one)
        have hc_vn := vonNeumann_congr (avgOp_pos SP j) (piDensity_pos _ _) (havg_u0.trans hop)
        rw [hc_vn, piDensity_vonNeumann _ _ (fun f =>
          pureSingleOp_trace1 (MP f) (sF f) (oneSenderQR (hw f)) (hgram_MP f) j (u₀ f) (hpos_f f))]
        refine sum_congr rfl fun f _ => ?_
        rw [pureSingleOp_vonNeumann (MP f) (sF f) (oneSenderQR (hw f)) (hgram_MP f) j (u₀ f) (hpos_f f)]
        exact (marginal_S _ j).trans (by rw [advance_oneSenderQR_ne (hw f) hji]; rfl)
      have hvn_cond : (∑ x, SP.P x * vonNeumann (SP.B j x) (SP.pos j x)) =
          ∑ f : F, partyS univ (c (e (.inl f))) j := by
        rw [jointPure_condS_eq MP sF (fun f => oneSenderQR (hw f)) hgram_MP j, jointQR_condS]
        refine sum_congr rfl fun f _ => ?_
        unfold stageColl mix evalAt ent
        have hterm (y : ∀ q, OneSenderOut i₀ q) :
            stageProb (oneSenderQR (hw f)) (sF f) y *
              partyS univ (stageState (oneSenderQR (hw f)) (sF f) y).a j =
            stageProb (oneSenderQR (hw f)) (sF f) y *
              partyS univ (c (e (.inl f))) j := by
          rw [stageState_oneSenderQR_weights (hw f) y]
        simp_rw [hterm]
        rw [← sum_mul, stageProb_total, one_mul]
      unfold senderInfo
      rw [hvn_avg, hvn_cond, ← sum_sub_distrib]
    rw [hinfo_eq, hinfo_SP]
    exact hg j hji
  have hbranch : ∀ x : (∀ q : Fin r, ∀ f : F, OneSenderOut i₀ q),
      0 < S.P x →
        HistoryTree r
          (Sum.elim
            (fun f => physPost (φ_in (e (.inl f))) (M f) (fun q => x q f))
            (fun u => φ_in (e (.inr u))))
          g_rest := by
    intro x hpos
    have hpos_f (f : F) : 0 < stageProb (oneSenderQR (hw f)) (sF f) (fun q => x q f) := by
      by_contra hle
      have hz : stageProb (oneSenderQR (hw f)) (sF f) (fun q => x q f) = 0 :=
        le_antisymm (not_lt.mp hle) (stageProb_nn _ _ _)
      have hp0 : S.P x = 0 := by
        refine prod_eq_zero (mem_univ f) ?_
        exact (oneSenderCanon_prob_eq (hw f) (fun q => x q f)).trans hz
      exact hpos.ne' hp0
    let φ_br : F ⊕ U → PhysFactor r :=
      Sum.elim
        (fun f => physPost (φ_in (e (.inl f))) (M f) (fun q => x q f))
        (fun u => φ_in (e (.inr u)))
    let U_inl (f : F) (q : Fin r) : Register (BasisIdx Qubit) →ₗᵢ[ℂ] Qubit :=
      (phaseResetIso i₀
        (stageState (oneSenderQR (hw f)) (sF f) (fun q' => x q' f)).z q).comp
        (toRegIso Qubit).symm.toLinearIsometry
    let U_inr (q : Fin r) : Register (BasisIdx Qubit) →ₗᵢ[ℂ] Qubit :=
      (toRegIso Qubit).symm.toLinearIsometry
    let U_br : ∀ z : F ⊕ U, ∀ q : Fin r, Register ((φ_br z).D q) →ₗᵢ[ℂ] Qubit := fun z =>
      match z with
      | Sum.inl f => U_inl f
      | Sum.inr _ => U_inr
    apply HistoryTree.localIso φ_br U_br
    have hiso_eq : (fun z : F ⊕ U => isoPhysFactor (φ_br z) (U_br z)) =
        (fun z : F ⊕ U => canonicalWFactor (hc (e z))) := by
      funext z
      cases z with
      | inl f =>
        apply physFactor_eq_sameD (D₀ := fun _ => BasisIdx Qubit)
        change piTensorOp (fun q => toRegOp (U_inl f q).toContinuousLinearMap)
            (physPost (canonicalWFactor (hw f).ha) (oneSenderCanon (hw f)) (fun q => x q f)).ψ =
          piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi (c (e (.inl f))))
        rw [oneSenderCanon_post_eq (hw f) _ (hpos_f f),
          pureFactorPost_oneSenderPure_ket (hw f) _ (hpos_f f)]
        have hc1 := congrArg (fun T => T (phaseKet (stageState (oneSenderQR (hw f)) (sF f) (fun q => x q f))))
          (piTensorOp_comp
            (fun q => toRegOp (U_inl f q).toContinuousLinearMap)
            (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)))
        dsimp only [comp_apply] at hc1
        rw [hc1]
        have hfn : (fun q => (toRegOp (U_inl f q).toContinuousLinearMap).comp
            (toRegOp (1 : Qubit →L[ℂ] Qubit))) =
            (fun q => (toRegOp (1 : Qubit →L[ℂ] Qubit)).comp
              (phaseResetIso i₀ (stageState (oneSenderQR (hw f)) (sF f) (fun q' => x q' f)).z q).toContinuousLinearMap) := by
          funext q; ext v
          dsimp only [U_inl, toRegOp, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp, Function.comp_apply]
          simp
        rw [hfn]
        have hc2 := congrArg (fun T => T (phaseKet (stageState (oneSenderQR (hw f)) (sF f) (fun q => x q f))))
          (piTensorOp_comp
            (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit))
            (fun q => (phaseResetIso i₀ (stageState (oneSenderQR (hw f)) (sF f) (fun q' => x q' f)).z q).toContinuousLinearMap))
        dsimp only [comp_apply] at hc2
        rw [← hc2, phaseReset_phaseKet hr i₀, stageState_oneSenderQR_weights (hw f)]
      | inr u =>
        apply physFactor_eq_sameD (D₀ := fun _ => BasisIdx Qubit)
        change piTensorOp (fun q => toRegOp (U_inr q).toContinuousLinearMap)
            (piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi (a (e (.inr u))))) =
          piTensorOp (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)) (psi (c (e (.inr u))))
        rw [hfixed u]
        have hc1 := congrArg (fun T => T (psi (a (e (.inr u)))))
          (piTensorOp_comp
            (fun q => toRegOp (U_inr q).toContinuousLinearMap)
            (fun _ => toRegOp (1 : Qubit →L[ℂ] Qubit)))
        dsimp only [comp_apply] at hc1
        rw [hc1]
        refine congrArg (fun L => piTensorOp L (psi (a (e (.inr u))))) (funext fun q => ?_)
        ext v
        dsimp only [U_inr, toRegOp, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry]
        simp
    rw [hiso_eq]
    exact HistoryTree.relabel e.symm (fun z => canonicalWFactor (hc (e z)))
      (by simpa only [Equiv.apply_symm_apply] using hcont)
  refine ⟨swOptBits S + ∑ x, S.P x * g_rest, ?_,
    HistoryTree.codedStage e φ_in M (fun _ => g_rest) hbranch⟩
  rw [← sum_mul, S.total, one_mul]
  linarith [hsw_opt]

theorem schedule_historyTree_canon {b : ℕ} (hb : 1 ≤ b) {a c : ℕ → ℝ} {g : ℝ}
    (h : Schedule (range (b + 1)) a c g) :
    ∃ G : ℝ, g ≤ G ∧
      HistoryTree (b + 1)
        (fun _ : Fin 1 => canonicalWFactor (index_valid (schedule_start h))) G := by
  have hr : 2 ≤ b + 1 := by omega
  induction h with
  | @stop a ha =>
    exact ⟨0, le_rfl, HistoryTree.terminate _⟩
  | @step a a' c g₁ g₂ h₁ h₂ ih =>
    obtain ⟨G₂, hG₂, htree₂⟩ := ih
    obtain ⟨i, hi, hp, hn, hl, hf⟩ := h₁.single
    let i₀ : Fin (b + 1) := ⟨i, mem_range.mp hi⟩
    have ha_v : Valid univ (indexed (b + 1) a) := index_valid h₁.start
    have ha'_v : Valid univ (indexed (b + 1) a') := index_valid (schedule_start h₂)
    have hw : WeakMove i₀ (indexed (b + 1) a) (indexed (b + 1) a') :=
      ⟨ha_v, hp, hn, hl, fun k hk =>
        (hf k.val (mem_erase.mpr ⟨fun he => hk (Fin.ext he), mem_range.mpr k.isLt⟩)).1⟩
    let e : (Fin 1 ⊕ Empty) ≃ Fin 1 := Equiv.sumEmpty (Fin 1) Empty
    obtain ⟨G, hG, htree⟩ := one_sender_historyTree_step hr e
      (fun _ => ha_v) (fun _ => ha'_v) (fun _ => hw) (fun u => Empty.elim u)
      (g_step := g₁)
      (fun j hj => by
        simp only [Fintype.sum_unique, index_party]
        exact (hf j.val (mem_erase.mpr ⟨fun he => hj (Fin.ext he), mem_range.mpr j.isLt⟩)).2)
      htree₂
    exact ⟨G, by linarith, htree⟩

def physSymRates (b : ℕ) : Set ℝ :=
  {R | ∃ (N₀ : ℕ) (_ : 0 < N₀) (g : ℝ),
    HistoryTree (b + 1)
      (fun _ : Fin N₀ => wPhysFactor (initial_valid (Nat.succ_pos b))) g ∧
    R = g / (N₀ : ℝ)}

theorem history_scope_theorem {b : ℕ} (hb : 2 ≤ b) :
    IsLUB (physSymRates b) (rate ((b : ℝ) + 1)) := by
  have hr : 2 ≤ b + 1 := by omega
  have hr_card : 2 ≤ (univ : Finset (Fin (b + 1))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  constructor
  · rintro R ⟨N₀, hN₀, g, htree, rfl⟩
    have hbd := historyTree_potential_bound hr htree
      (fun _ => startState (initial_valid (Nat.succ_pos b)))
      (fun _ => wPhysFactor_representable _)
    have hpot : potential univ (initial (b + 1)) = rate ((b : ℝ) + 1) * log 2 := by
      have heval : initial (b + 1) =
          (fun _ : Fin (b + 1) => 1 / ((univ : Finset (Fin (b + 1))).card : ℝ)) := by
        funext _; simp [initial]
      rw [heval, potential_W hr_card]
      simp [card_univ]
    simp only [startState, hpot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbd
    have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
    rw [div_le_iff₀ hN_pos, mul_comm]
    exact le_of_mul_le_mul_right (by linarith) log_two_pos
  · intro U hU
    apply (grid_optimal hb).2.2
    rintro g ⟨c, hsch⟩
    obtain ⟨G, hG, htree_can⟩ := schedule_historyTree_canon (by omega) hsch
    have hfn_eq : (fun _ : Fin 1 => canonicalWFactor (index_valid (schedule_start hsch))) =
        (fun _ : Fin 1 => canonicalWFactor (initial_valid (Nat.succ_pos b))) := by
      funext _
      apply canonicalWFactor_congr
      funext j
      simp [indexed, initial]
    rw [hfn_eq] at htree_can
    have htree_w :
        HistoryTree (b + 1)
          (fun _ : Fin 1 => wPhysFactor (initial_valid (Nat.succ_pos b))) G :=
      HistoryTree.localIso _ (fun _ _ => LinearIsometry.id) htree_can
    have hmem : G / ((1 : ℕ) : ℝ) ∈ physSymRates b :=
      ⟨1, Nat.one_pos, G, htree_w, rfl⟩
    have hGU := hU hmem
    rw [Nat.cast_one, div_one] at hGU
    exact hG.trans hGU

def orbitSetWeights {b : ℕ} (i : Fin (b + 1)) (a c : Fin (b + 1) → ℝ)
    (S : Finset (Fin (b + 1))) (σ : Perm (Fin (b + 1))) : Fin (b + 1) → ℝ :=
  if σ i ∈ S then permute a σ else permute c σ

theorem orbitSetWeights_valid {b : ℕ} (i : Fin (b + 1))
    {a c : Fin (b + 1) → ℝ} (ha : Valid univ a) (hc : Valid univ c)
    (S : Finset (Fin (b + 1))) (σ : Perm (Fin (b + 1))) :
    Valid univ (orbitSetWeights i a c S σ) := by
  unfold orbitSetWeights
  split
  · exact perm_valid ha σ
  · exact perm_valid hc σ

theorem pooled_move_historyTree {b : ℕ} (hb : 0 < b)
    {i : Fin (b + 1)} {a c : Fin (b + 1) → ℝ} (hw : WeakMove i a c)
    {g_rest : ℝ}
    (hcont : HistoryTree (b + 1)
      (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid (weak_valid hw) σ)) g_rest) :
    ∃ G : ℝ,
      ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * pay i a c / (b : ℝ)) / log 2 + g_rest ≤ G ∧
      HistoryTree (b + 1)
        (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid hw.ha σ)) G := by
  have hr : 2 ≤ b + 1 := by omega
  have hc : Valid univ c := weak_valid hw
  have hset : ∀ (S : Finset (Fin (b + 1))),
      ∃ G : ℝ,
        ((∑ s ∈ S, (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ)) / log 2) +
          g_rest ≤ G ∧
        HistoryTree (b + 1)
          (fun σ : Perm (Fin (b + 1)) =>
            canonicalWFactor (orbitSetWeights_valid i hw.ha hc S σ)) G := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨g_rest, ?_, ?_⟩
      · simp
      · have hfn : (fun σ : Perm (Fin (b + 1)) =>
            canonicalWFactor (orbitSetWeights_valid i hw.ha hc ∅ σ)) =
            (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid hc σ)) := by
          funext σ
          apply canonicalWFactor_congr
          simp [orbitSetWeights]
        rw [hfn]
        exact hcont
    | @insert s S' hns ih =>
      obtain ⟨G_prev, hG_prev, htree_prev⟩ := ih
      let F_s := {σ : Perm (Fin (b + 1)) // σ i = s}
      let U_s := {σ : Perm (Fin (b + 1)) // σ i ≠ s}
      let e_s : (F_s ⊕ U_s) ≃ Perm (Fin (b + 1)) := {
        toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun σ => if h : σ i = s then Sum.inl ⟨σ, h⟩ else Sum.inr ⟨σ, h⟩
        left_inv := by
          rintro (⟨σ, h⟩ | ⟨σ, h⟩) <;> simp [h]
        right_inv := fun σ => by by_cases h : σ i = s <;> simp [h] }
      have hw_s (f : F_s) :
          WeakMove s
            (orbitSetWeights i a c (insert s S') (e_s (.inl f)))
            (orbitSetWeights i a c S' (e_s (.inl f))) := by
        rcases f with ⟨σ, hσ⟩
        dsimp only [e_s, Equiv.coe_fn_mk, Sum.elim_inl, orbitSetWeights]
        rw [hσ, ite_eq_left (mem_insert_self s S'), ite_eq_right hns, ← hσ]
        exact perm_move hw σ
      have hfix_s (u : U_s) :
          orbitSetWeights i a c S' (e_s (.inr u)) =
            orbitSetWeights i a c (insert s S') (e_s (.inr u)) := by
        rcases u with ⟨σ, hσ⟩
        dsimp only [e_s, Equiv.coe_fn_mk, Sum.elim_inr, orbitSetWeights]
        simp [mem_insert, hσ]
      let g_s : ℝ := ((∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ)) / log 2
      have hg_s (j : Fin (b + 1)) (hj : j ≠ s) :
          g_s * log 2 ≤ ∑ f : F_s,
            (partyS univ (orbitSetWeights i a c (insert s S') (e_s (.inl f))) j -
              partyS univ (orbitSetWeights i a c S' (e_s (.inl f))) j) := by
        dsimp only [g_s]
        rw [div_mul_cancel₀ _ log_two_pos.ne']
        let d := fun q => partyS univ a q - partyS univ c q
        have ht := role_average i s j d hj
        rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ht
        have hbp : (b : ℝ) ≠ 0 := by positivity
        have hrole : (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ) =
            roleSum i s j d := by
          rw [div_eq_iff hbp, mul_comm (roleSum _ _ _ _), ht]
          simp only [inGroup, pay, d, sum_sub_distrib]
        rw [hrole]
        unfold roleSum
        rw [← Finset.sum_filter,
          Finset.sum_subtype (p := fun σ : Perm (Fin (b + 1)) => σ i = s)
            (univ.filter (fun σ : Perm (Fin (b + 1)) => σ i = s))
            (fun _ => by simp)]
        refine le_of_eq (sum_congr rfl fun f _ => ?_)
        rcases f with ⟨σ, hσ⟩
        dsimp only [e_s, Equiv.coe_fn_mk, Sum.elim_inl, orbitSetWeights]
        rw [hσ, ite_eq_left (mem_insert_self s S'), ite_eq_right hns, perm_entropy, perm_entropy]
      obtain ⟨G_new, hG_new, htree_new⟩ :=
        one_sender_historyTree_step hr e_s
          (orbitSetWeights_valid i hw.ha hc (insert s S'))
          (orbitSetWeights_valid i hw.ha hc S')
          hw_s hfix_s hg_s htree_prev
      refine ⟨G_new, ?_, htree_new⟩
      rw [sum_insert hns, add_div]
      dsimp only [g_s] at hG_new
      linarith
  obtain ⟨G, hG, htree⟩ := hset univ
  refine ⟨G, ?_, ?_⟩
  · have hsum_cred :
        (∑ s : Fin (b + 1), (∑ σ : Perm (Fin (b + 1)), inGroup i s σ) * pay i a c / (b : ℝ)) =
          (Fintype.card (Perm (Fin (b + 1))) : ℝ) * pay i a c / (b : ℝ) := by
      have he : (∑ s : Fin (b + 1), ∑ σ : Perm (Fin (b + 1)), inGroup i s σ) =
          (Fintype.card (Perm (Fin (b + 1))) : ℝ) := by
        rw [sum_comm]; simp [inGroup]
      rw [← sum_div, ← sum_mul, he]
    rwa [hsum_cred] at hG
  · have hfn : (fun σ : Perm (Fin (b + 1)) =>
        canonicalWFactor (orbitSetWeights_valid i hw.ha hc univ σ)) =
        (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid hw.ha σ)) := by
      funext σ
      apply canonicalWFactor_congr
      simp [orbitSetWeights]
    rwa [hfn] at htree

theorem pooled_historyTree_canon {b : ℕ} (hb : 0 < b)
    {a c : Fin (b + 1) → ℝ} {g : ℝ} (h : Pooled a c g) :
    Valid univ c ∧
      ∃ G : ℝ,
        ((Fintype.card (Perm (Fin (b + 1))) : ℝ) * g / (b : ℝ)) / log 2 ≤ G ∧
        HistoryTree (b + 1)
          (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid (pooled_valid h) σ)) G := by
  induction h with
  | @stop a ha =>
    refine ⟨ha, 0, ?_, HistoryTree.terminate _⟩
    simp
  | @move a a' _ g_rest i ha hp hn hl he hnext ih =>
    obtain ⟨hc, G₂, hG₂, htree₂⟩ := ih
    have hw : WeakMove i a a' := ⟨ha, hp, hn, hl, he⟩
    have hfn : (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid (pooled_valid hnext) σ)) =
        (fun σ : Perm (Fin (b + 1)) => canonicalWFactor (perm_valid (weak_valid hw) σ)) := by
      funext σ
      exact canonicalWFactor_congr _ _ rfl
    rw [hfn] at htree₂
    obtain ⟨G, hG, htree⟩ := pooled_move_historyTree hb hw htree₂
    refine ⟨hc, G, ?_, htree⟩
    rw [mul_add, add_div, add_div]
    linarith

def physOrbitRatesNat {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : Set ℝ :=
  {R | ∃ (N₀ : ℕ) (_ : 0 < N₀) (g : ℝ),
    HistoryTree r
      (fun p : Fin N₀ × Perm (Fin r) => wPhysFactor (perm_valid ha p.2)) g ∧
    R = (g * log 2) / ((N₀ : ℝ) * (Fintype.card (Perm (Fin r)) : ℝ))}

def physOrbitRatesBits {r : ℕ} {a : Fin r → ℝ} (ha : Valid univ a) : Set ℝ :=
  {R | ∃ (N₀ : ℕ) (_ : 0 < N₀) (g : ℝ),
    HistoryTree r
      (fun p : Fin N₀ × Perm (Fin r) => wPhysFactor (perm_valid ha p.2)) g ∧
    R = g / ((N₀ : ℝ) * (Fintype.card (Perm (Fin r)) : ℝ))}

/-- Corollary 9 on the explicit finite conditional history tree `HistoryTree`
(in nats per individual factor, matching `potential univ a`): across any number
`N₀ ≥ 1` of full permutation-orbit bundles `Ψ_a = ⨂_{π ∈ S_{b+1}} ψ(π a)`
(counting repeated weight vectors with full multiplicity `(b + 1)!`), the
supremum of expected total credit per individual factor equals `potential univ a`. -/
theorem history_orbit_optimal {b : ℕ} (hb : 0 < b)
    {a : Fin (b + 1) → ℝ} (ha : Valid univ a) :
    IsLUB (physOrbitRatesNat ha) (potential univ a) := by
  have hr : 2 ≤ b + 1 := by omega
  have hr_card : 2 ≤ Fintype.card (Fin (b + 1)) := by rw [Fintype.card_fin]; omega
  let L : ℝ := (Fintype.card (Perm (Fin (b + 1))) : ℝ)
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Fintype.card_pos
  have hbp : 0 < (b : ℝ) := by positivity
  constructor
  · rintro R ⟨N₀, hN₀, g, htree, rfl⟩
    have hbd := historyTree_potential_bound hr htree
      (fun p => startState (perm_valid ha p.2))
      (fun _ => wPhysFactor_representable _)
    simp only [startState, perm_potential, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at hbd
    have hNL : 0 < (N₀ : ℝ) * L := mul_pos (by exact_mod_cast hN₀) hL
    rwa [div_le_iff₀ hNL, mul_comm (potential univ a)]
  · intro U hU
    have hbm1 : ((Fintype.card (Fin (b + 1)) : ℝ) - 1) = (b : ℝ) := by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply le_of_mul_le_mul_left (a := (b : ℝ)) _ hbp
    rw [← hbm1]
    apply (pooled_optimal ha hr_card).2
    rintro g ⟨c, hpool⟩
    obtain ⟨_, G, hG, htree_can⟩ := pooled_historyTree_canon hb hpool
    let e1 : (Fin 1 × Perm (Fin (b + 1))) ≃ Perm (Fin (b + 1)) :=
      Equiv.uniqueProd (Perm (Fin (b + 1))) (Fin 1)
    have htree_rel : HistoryTree (b + 1)
        (fun p : Fin 1 × Perm (Fin (b + 1)) => canonicalWFactor (perm_valid ha p.2)) G :=
      HistoryTree.relabel e1.symm
        (fun p : Fin 1 × Perm (Fin (b + 1)) => canonicalWFactor (perm_valid ha p.2))
        (by
          have hfn : (fun σ : Perm (Fin (b + 1)) =>
              canonicalWFactor (perm_valid ha (e1.symm σ).2)) =
              (fun σ : Perm (Fin (b + 1)) =>
                canonicalWFactor (perm_valid (pooled_valid hpool) σ)) := by
            funext σ
            exact canonicalWFactor_congr _ _ rfl
          rwa [hfn])
    have htree_w :
        HistoryTree (b + 1)
          (fun p : Fin 1 × Perm (Fin (b + 1)) => wPhysFactor (perm_valid ha p.2)) G :=
      HistoryTree.localIso _ (fun _ _ => LinearIsometry.id) htree_rel
    have hmem : (G * log 2) / (((1 : ℕ) : ℝ) * L) ∈ physOrbitRatesNat ha :=
      ⟨1, Nat.one_pos, G, htree_w, rfl⟩
    have hGU := hU hmem
    rw [Nat.cast_one, one_mul, div_le_iff₀ hL] at hGU
    have hG_nat : L * g / (b : ℝ) ≤ G * log 2 := (div_le_iff₀ log_two_pos).mp hG
    have hle : L * g / (b : ℝ) ≤ U * L := hG_nat.trans hGU
    rw [hbm1, mul_comm _ U]
    have hle' : L * (g / (b : ℝ)) ≤ L * U := by
      calc L * (g / (b : ℝ)) = L * g / (b : ℝ) := (mul_div_assoc L g (b : ℝ)).symm
        _ ≤ U * L := hle
        _ = L * U := mul_comm U L
    exact (div_le_iff₀ hbp).mp (le_of_mul_le_mul_left hle' hL)

/-- Corollary 9 in bits per individual factor (`potential univ a / log 2`). -/
theorem history_orbit_optimal_bits {b : ℕ} (hb : 0 < b)
    {a : Fin (b + 1) → ℝ} (ha : Valid univ a) :
    IsLUB (physOrbitRatesBits ha) (potential univ a / log 2) := by
  have hnat := history_orbit_optimal hb ha
  constructor
  · rintro R ⟨N₀, hN₀, g, htree, rfl⟩
    have hmem : (g * log 2) / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ)) ∈
        physOrbitRatesNat ha :=
      ⟨N₀, hN₀, g, htree, rfl⟩
    have hle := hnat.1 hmem
    rw [le_div_iff₀ log_two_pos]
    calc (g / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ))) * log 2
        = (g * log 2) / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ)) :=
          div_mul_eq_mul_div _ _ _
      _ ≤ potential univ a := hle
  · intro U hU
    rw [div_le_iff₀ log_two_pos]
    apply hnat.2
    rintro R ⟨N₀, hN₀, g, htree, rfl⟩
    have hmem : g / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ)) ∈
        physOrbitRatesBits ha :=
      ⟨N₀, hN₀, g, htree, rfl⟩
    have hle := hU hmem
    calc (g * log 2) / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ))
        = (g / ((N₀ : ℝ) * (Fintype.card (Perm (Fin (b + 1))) : ℝ))) * log 2 :=
          (div_mul_eq_mul_div _ _ _).symm
      _ ≤ U * log 2 := mul_le_mul_of_nonneg_right hle log_two_pos.le


end HistoryTreeAttainability

end
end S7
