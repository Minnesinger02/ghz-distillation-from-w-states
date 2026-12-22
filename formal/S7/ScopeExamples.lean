module

public import S7.JointStage
public import S7.Achievability

/-! Scope examples from Section 6.1 and Theorem 2: strict superadditivity
of the all-subset Salek-Winter rate program on complementary Bell pairs,
and an explicit two-copy collective pure instrument on W₃⊗W₃ whose
positive-probability post-measurement pure state does not factor into
single-copy states. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section

def idQR : QR Unit where
  A _ := 1
  B _ := 0
  C _ := 1
  col0 := by simp
  col1 := by simp
  orth := by simp
  diag₀ _ := by simp
  diag₁ _ := by simp

def compQR : QR Bool where
  A b := if b then 0 else 1
  B _ := 0
  C b := if b then 1 else 0
  col0 := by rw [Fintype.sum_bool]; simp
  col1 := by rw [Fintype.sum_bool]; simp
  orth := by simp
  diag₀ b := by cases b <;> simp
  diag₁ b := by cases b <;> simp

theorem advance_idQR_weights {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (s : PhaseState ι) :
    (advance idQR i s ()).a = s.a := by
  have hop : born (aligned idQR s) univ i s.a () = 1 := by
    simpa [outProb] using outProb_total idQR i s
  have hα : alpha (aligned idQR s) () = 1 := by
    simp [alpha, aligned, idQR, Complex.normSq_eq_norm_sq, phasor_unit]
  have hγ : gamma (aligned idQR s) () = 1 := by
    simp [gamma, aligned, idQR]
  funext j
  change child (aligned idQR s) univ i s.a () j = s.a j
  unfold child
  rw [hop, hα, hγ]
  by_cases hij : j = i
  · subst j; simp
  · simp [hij]

section BellSuperadditivity

def BellOut : Fin 3 → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => Unit

instance bellOutFintype : ∀ i : Fin 3, Fintype (BellOut i)
  | 0 => inferInstanceAs (Fintype Bool)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype Unit)

instance bellOutDecEq : ∀ i : Fin 3, DecidableEq (BellOut i)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | 2 => inferInstanceAs (DecidableEq Unit)

def bellInst : ∀ i : Fin 3, QR (BellOut i)
  | 0 => compQR
  | 1 => idQR
  | 2 => idQR

theorem bellOut_subsingleton {k : Fin 3} (hk : k ≠ 0) :
    Subsingleton (BellOut k) := by
  fin_cases k
  · exact (hk rfl).elim
  · change Subsingleton Unit; infer_instance
  · change Subsingleton Unit; infer_instance

theorem advance_bellInst_weights {j : Fin 3} (hj : j ≠ 0)
    (s : PhaseState (Fin 3)) (u : BellOut j) :
    (advance (bellInst j) j s u).a = s.a := by
  fin_cases j
  · exact (hj rfl).elim
  · change (advance idQR 1 s u).a = s.a
    exact advance_idQR_weights 1 s
  · change (advance idQR 2 s u).a = s.a
    exact advance_idQR_weights 2 s

def bellAB : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2
  | 2 => 0

def bellAC : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 0
  | 2 => 1 / 2

theorem bellAB_valid : Valid univ bellAB := by
  refine ⟨fun i _ => ?_, ?_⟩
  · fin_cases i <;> norm_num [bellAB]
  · rw [Fin.sum_univ_three]; norm_num [bellAB]

theorem bellAC_valid : Valid univ bellAC := by
  refine ⟨fun i _ => ?_, ?_⟩
  · fin_cases i <;> norm_num [bellAC]
  · rw [Fin.sum_univ_three]; norm_num [bellAC]

def stateAB : PhaseState (Fin 3) := startState bellAB_valid
def stateAC : PhaseState (Fin 3) := startState bellAC_valid

theorem f_quarter_mul_log2 : f (1 / 4) * log 2 = log 2 := by
  have hs := f_symmetric (r := 2) (by norm_num)
  have h1 : ((2 : ℝ) - 1) * (1 / 2) ^ 2 = 1 / 4 := by norm_num
  rw [h1] at hs
  rw [hs, bits, div_mul_cancel₀ _ log_two_pos.ne',
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  dsimp only
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, log_div (by norm_num) (by norm_num), log_one]
  ring

theorem partyS_bellAB_one : partyS univ bellAB 1 = log 2 := by
  unfold partyS
  have hs : ∑ k ∈ (univ : Finset (Fin 3)).erase 1, bellAB k = 1 / 2 := by
    rw [sum_erase_eq_sub (mem_univ 1), Fin.sum_univ_three]
    norm_num [bellAB]
  rw [hs]
  change f ((1 / 2 : ℝ) * (1 / 2)) * log 2 = log 2
  norm_num [f_quarter_mul_log2]

theorem partyS_bellAB_two : partyS univ bellAB 2 = 0 := by
  unfold partyS
  change f (0 * _) * log 2 = 0
  rw [zero_mul, f_zero, zero_mul]

theorem partyS_bellAC_one : partyS univ bellAC 1 = 0 := by
  unfold partyS
  change f (0 * _) * log 2 = 0
  rw [zero_mul, f_zero, zero_mul]

theorem partyS_bellAC_two : partyS univ bellAC 2 = log 2 := by
  unfold partyS
  have hs : ∑ k ∈ (univ : Finset (Fin 3)).erase 2, bellAC k = 1 / 2 := by
    rw [sum_erase_eq_sub (mem_univ 2), Fin.sum_univ_three]
    norm_num [bellAC]
  rw [hs]
  change f ((1 / 2 : ℝ) * (1 / 2)) * log 2 = log 2
  norm_num [f_quarter_mul_log2]

theorem bell_post_entropy_zero (s : PhaseState (Fin 3))
    (hs0 : s.a 0 = 1 / 2) (hsum : ∑ k : Fin 3, s.a k = 1)
    (hprod0 : s.a 1 * s.a 2 = 0)
    (x : ∀ i : Fin 3, BellOut i) (j : Fin 3) (hj : j ≠ 0) :
    partyS univ (stageState bellInst s x).a j = 0 := by
  have hvac0 : vac univ s.a = 0 := by
    unfold vac
    rw [hsum, sub_self, Real.sqrt_zero]
  have h1 : histState bellInst s 1
      (stepEquiv BellOut (by decide : 0 < 3) (zeroPrefix BellOut, x 0)) =
      advance compQR 0 s (x 0) :=
    histState_step bellInst s (by decide : 0 < 3) (zeroPrefix BellOut, x 0)
  have h2 (m : ℕ) (hm : m < 3) (hm0 : m ≠ 0)
      (p : Prefix BellOut m × BellOut ⟨m, hm⟩) :
      (histState bellInst s (m + 1) (stepEquiv BellOut hm p)).a =
        (histState bellInst s m p.1).a := by
    rw [histState_step]
    have hmk : (⟨m, hm⟩ : Fin 3) ≠ 0 := fun h => hm0 (congrArg Fin.val h)
    exact advance_bellInst_weights hmk _ _
  let z3 := (fullEquiv BellOut).symm x
  let p2 := (stepEquiv BellOut (by decide : 2 < 3)).symm z3
  let p1 := (stepEquiv BellOut (by decide : 1 < 3)).symm p2.1
  let p0 := (stepEquiv BellOut (by decide : 0 < 3)).symm p1.1
  have hz3 : z3 = stepEquiv BellOut (by decide : 2 < 3) p2 :=
    ((stepEquiv BellOut (by decide : 2 < 3)).apply_symm_apply z3).symm
  have hp2 : p2.1 = stepEquiv BellOut (by decide : 1 < 3) p1 :=
    ((stepEquiv BellOut (by decide : 1 < 3)).apply_symm_apply p2.1).symm
  have hp1 : p1.1 = stepEquiv BellOut (by decide : 0 < 3) p0 :=
    ((stepEquiv BellOut (by decide : 0 < 3)).apply_symm_apply p1.1).symm
  have hp0_eq : p0 = (zeroPrefix BellOut, x 0) := by
    refine Prod.ext (zeroPrefix_eq p0.1) ?_
    have e1 : (stepEquiv BellOut (by decide : 0 < 3) p0) ⟨0, by decide⟩ = p0.2 := by
      simp [stepEquiv]
    have e2 : (stepEquiv BellOut (by decide : 1 < 3) p1) ⟨0, by decide⟩ =
        p1.1 ⟨0, by decide⟩ := by
      simp [stepEquiv]
    have e3 : (stepEquiv BellOut (by decide : 2 < 3) p2) ⟨0, by decide⟩ =
        p2.1 ⟨0, by decide⟩ := by
      simp [stepEquiv]
    rw [← hp1] at e1
    rw [← hp2] at e2
    rw [← hz3] at e3
    exact e1.symm.trans (e2.symm.trans e3.symm)
  have ha_eq : (stageState bellInst s x).a = (advance compQR 0 s (x 0)).a := by
    change (histState bellInst s 3 z3).a = _
    rw [hz3, h2 2 (by decide) (by decide) p2,
      hp2, h2 1 (by decide) (by decide) p1,
      hp1, hp0_eq, h1]
  rw [ha_eq]
  change partyS univ (child (aligned compQR s) univ 0 s.a (x 0)) j = 0
  have hb : (x 0 : Bool) = false ∨ (x 0 : Bool) = true := by
    cases h : (x 0 : Bool)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hb with hxf | hxt
  · have hα : alpha (aligned compQR s) (x 0) = 1 := by
      simp [alpha, aligned, compQR, hxf, Complex.normSq_eq_norm_sq, phasor_unit]
    have hγ : gamma (aligned compQR s) (x 0) = 0 := by
      simp [gamma, aligned, compQR, hxf]
    have hvm : vacuumMass (aligned compQR s) univ 0 s.a (x 0) = 0 := by
      simp [vacuumMass, vAmp, hvac0, aligned, compQR, hxf]
    have hprob : born (aligned compQR s) univ 0 s.a (x 0) = 1 / 2 := by
      unfold born
      rw [hvm, hα, hγ, sum_erase_eq_sub (mem_univ 0), hsum, hs0]
      ring
    have hw0 : child (aligned compQR s) univ 0 s.a (x 0) 0 = 0 := by
      unfold child
      rw [ite_eq_left rfl, hγ, mul_zero, zero_div]
    have hwj (k : Fin 3) (hk : k ≠ 0) :
        child (aligned compQR s) univ 0 s.a (x 0) k = 2 * s.a k := by
      unfold child
      rw [ite_eq_right hk, hα, hprob]
      ring
    unfold partyS
    have hprod : child (aligned compQR s) univ 0 s.a (x 0) j *
        (∑ k ∈ (univ : Finset (Fin 3)).erase j, child (aligned compQR s) univ 0 s.a (x 0) k) =
        4 * (s.a 1 * s.a 2) := by
      rw [sum_erase_eq_sub (mem_univ j), Fin.sum_univ_three, hw0,
        hwj 1 (by decide), hwj 2 (by decide)]
      fin_cases j
      · exact (hj rfl).elim
      · change child (aligned compQR s) univ 0 s.a (x 0) 1 *
            (0 + 2 * s.a 1 + 2 * s.a 2 - child (aligned compQR s) univ 0 s.a (x 0) 1) = _
        rw [hwj 1 (by decide)]
        ring
      · change child (aligned compQR s) univ 0 s.a (x 0) 2 *
            (0 + 2 * s.a 1 + 2 * s.a 2 - child (aligned compQR s) univ 0 s.a (x 0) 2) = _
        rw [hwj 2 (by decide)]
        ring
    rw [hprod, hprod0, mul_zero, f_zero, zero_mul]
  · have hα : alpha (aligned compQR s) (x 0) = 0 := by
      simp [alpha, aligned, compQR, hxt]
    have hwj : child (aligned compQR s) univ 0 s.a (x 0) j = 0 := by
      unfold child
      rw [ite_eq_right hj, hα, zero_div, zero_mul]
    unfold partyS
    rw [hwj, zero_mul, f_zero, zero_mul]

theorem bell_senderInfo {F : Type} [Fintype F] [DecidableEq F]
    (s : F → PhaseState (Fin 3))
    (hs0 : ∀ f, (s f).a 0 = 1 / 2)
    (hsum : ∀ f, ∑ k : Fin 3, (s f).a k = 1)
    (hprod0 : ∀ f, (s f).a 1 * (s f).a 2 = 0)
    (j : Fin 3) (hj : j ≠ 0) :
    senderInfo (jointQRStage (fun _ : F => bellInst) s) j =
      ∑ f : F, partyS univ (s f).a j := by
  let S := jointQRStage (fun _ : F => bellInst) s
  have hsub : Subsingleton (F → BellOut j) := by
    have := bellOut_subsingleton hj
    infer_instance
  have hne_j : Nonempty (BellOut j) := by
    fin_cases j
    · exact (hj rfl).elim
    · exact ⟨()⟩
    · exact ⟨()⟩
  let u₀ : F → BellOut j := fun _ => Classical.choice hne_j
  have hfilt : univ.filter (fun x : ∀ i : Fin 3, F → BellOut i => x j = u₀) = univ := by
    ext x
    simp [Subsingleton.elim (x j) u₀]
  have hsp1 : singleProb S j u₀ = 1 := by
    unfold singleProb
    rw [hfilt]
    exact S.total
  have havg_eq : avgOp S j = singleOp S j u₀ := by
    unfold avgOp singleOp
    rw [hsp1, hfilt, inv_one, Complex.ofReal_one, one_smul]
  have htr1 (t : PhaseState (Fin 3)) : trState (reduceTo j (phaseKet t)) 1 = 1 := by
    rw [← spectral_obs (reduceTo j (phaseKet t)) (reduce_pos _ _)]
    exact marginal_one t j
  have hop := jointQR_singleOp (fun _ : F => bellInst) s j u₀ (by rw [hsp1]; exact zero_lt_one)
  have hvn_avg : vonNeumann (avgOp S j) (avgOp_pos S j) =
      ∑ f : F, partyS univ (s f).a j := by
    have hc : vonNeumann (avgOp S j) (avgOp_pos S j) =
        vonNeumann (tensorDensity
          (fun f => reduceTo j (phaseKet (advance (bellInst j) j (s f) (u₀ f))))
          (fun _ => reduce_pos j _)) (tensorDensity_pos _ _) := by
      congr 1
      exact havg_eq.trans hop
    rw [hc, tensorDensity_vonNeumann _ _ (fun _ => htr1 _)]
    refine sum_congr rfl fun f _ => ?_
    exact (marginal_S _ j).trans (by rw [advance_bellInst_weights hj (s f) (u₀ f)])
  have hvn_cond : (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) = 0 := by
    rw [jointQR_condS]
    refine sum_eq_zero fun f _ => ?_
    unfold stageColl
    refine sum_eq_zero fun y _ => ?_
    change stageProb bellInst (s f) y * partyS univ (stageState bellInst (s f) y).a j = 0
    rw [bell_post_entropy_zero (s f) (hs0 f) (hsum f) (hprod0 f) y j hj, mul_zero]
  unfold senderInfo
  change vonNeumann (avgOp S j) (avgOp_pos S j) -
    (∑ x, S.P x * vonNeumann (S.B j x) (S.pos j x)) = _
  rw [hvn_avg, hvn_cond, sub_zero]

def bellStageAB : StageOut (Fin 3) (fun i => Unit → BellOut i) (fun _ => Qubits Unit) :=
  jointQRStage (fun _ : Unit => bellInst) (fun _ => stateAB)

def bellStageAC : StageOut (Fin 3) (fun i => Unit → BellOut i) (fun _ => Qubits Unit) :=
  jointQRStage (fun _ : Unit => bellInst) (fun _ => stateAC)

def bellPairFactors : Bool → PhaseState (Fin 3)
  | false => stateAB
  | true => stateAC

def bellStageJoint : StageOut (Fin 3) (fun i => Bool → BellOut i) (fun _ => Qubits Bool) :=
  jointQRStage (fun _ : Bool => bellInst) bellPairFactors

theorem erase_zero_fin3 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by
  decide

theorem bell_pooling_superadditive :
    IsGreatest {g | ∃ R, SWFeasible bellStageAB R ∧
      g = shannon bellStageAB.P - ∑ k, R k} 0 ∧
    IsGreatest {g | ∃ R, SWFeasible bellStageAC R ∧
      g = shannon bellStageAC.P - ∑ k, R k} 0 ∧
    IsGreatest {g | ∃ R, SWFeasible bellStageJoint R ∧
      g = shannon bellStageJoint.P - ∑ k, R k} (log 2) := by
  have hr : 2 ≤ Fintype.card (Fin 3) := by decide
  have hsub1 : ∀ k : Fin 3, k ≠ 0 → Subsingleton (Unit → BellOut k) := fun k hk => by
    have := bellOut_subsingleton hk
    infer_instance
  have hsub2 : ∀ k : Fin 3, k ≠ 0 → Subsingleton (Bool → BellOut k) := fun k hk => by
    have := bellOut_subsingleton hk
    infer_instance
  have hsumAB : ∑ k : Fin 3, stateAB.a k = 1 := by
    change ∑ k : Fin 3, bellAB k = 1
    rw [Fin.sum_univ_three]; norm_num [bellAB]
  have hsumAC : ∑ k : Fin 3, stateAC.a k = 1 := by
    change ∑ k : Fin 3, bellAC k = 1
    rw [Fin.sum_univ_three]; norm_num [bellAC]
  have hne : ((univ : Finset (Fin 3)).erase 0).Nonempty := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h := one_sender_sw bellStageAB (i := 0) hr hsub1
    have hinf : ((univ : Finset (Fin 3)).erase 0).inf' hne (senderInfo bellStageAB) = 0 := by
      apply le_antisymm
      · have h2 : (2 : Fin 3) ∈ (univ : Finset (Fin 3)).erase 0 := by decide
        refine (inf'_le _ h2).trans_eq ?_
        rw [bellStageAB, bell_senderInfo _ (fun _ => rfl) (fun _ => hsumAB)
          (fun _ => by change bellAB 1 * bellAB 2 = 0; norm_num [bellAB]) 2 (by decide)]
        simp [stateAB, startState, partyS_bellAB_two]
      · refine le_inf' hne _ fun j hj => ?_
        have hj0 : j ≠ 0 := (mem_erase.mp hj).1
        rw [bellStageAB, bell_senderInfo _ (fun _ => rfl) (fun _ => hsumAB)
          (fun _ => by change bellAB 1 * bellAB 2 = 0; norm_num [bellAB]) j hj0]
        simp only [Fintype.sum_unique, stateAB, startState]
        fin_cases j
        · exact (hj0 rfl).elim
        · change 0 ≤ partyS univ bellAB 1
          rw [partyS_bellAB_one]; exact log_two_pos.le
        · change 0 ≤ partyS univ bellAB 2
          rw [partyS_bellAB_two]
    simpa only [hinf] using h
  · have h := one_sender_sw bellStageAC (i := 0) hr hsub1
    have hinf : ((univ : Finset (Fin 3)).erase 0).inf' hne (senderInfo bellStageAC) = 0 := by
      apply le_antisymm
      · have h1 : (1 : Fin 3) ∈ (univ : Finset (Fin 3)).erase 0 := by decide
        refine (inf'_le _ h1).trans_eq ?_
        rw [bellStageAC, bell_senderInfo _ (fun _ => rfl) (fun _ => hsumAC)
          (fun _ => by change bellAC 1 * bellAC 2 = 0; norm_num [bellAC]) 1 (by decide)]
        simp [stateAC, startState, partyS_bellAC_one]
      · refine le_inf' hne _ fun j hj => ?_
        have hj0 : j ≠ 0 := (mem_erase.mp hj).1
        rw [bellStageAC, bell_senderInfo _ (fun _ => rfl) (fun _ => hsumAC)
          (fun _ => by change bellAC 1 * bellAC 2 = 0; norm_num [bellAC]) j hj0]
        simp only [Fintype.sum_unique, stateAC, startState]
        fin_cases j
        · exact (hj0 rfl).elim
        · change 0 ≤ partyS univ bellAC 1
          rw [partyS_bellAC_one]
        · change 0 ≤ partyS univ bellAC 2
          rw [partyS_bellAC_two]; exact log_two_pos.le
    simpa only [hinf] using h
  · have h := one_sender_sw bellStageJoint (i := 0) hr hsub2
    have hs0 (f : Bool) : (bellPairFactors f).a 0 = 1 / 2 := by cases f <;> rfl
    have hsumJ (f : Bool) : ∑ k : Fin 3, (bellPairFactors f).a k = 1 := by
      cases f
      · exact hsumAB
      · exact hsumAC
    have hprodJ (f : Bool) : (bellPairFactors f).a 1 * (bellPairFactors f).a 2 = 0 := by
      cases f
      · change bellAB 1 * bellAB 2 = 0; norm_num [bellAB]
      · change bellAC 1 * bellAC 2 = 0; norm_num [bellAC]
    have hval (j : Fin 3) (hj : j ≠ 0) : senderInfo bellStageJoint j = log 2 := by
      rw [bellStageJoint, bell_senderInfo bellPairFactors hs0 hsumJ hprodJ j hj,
        Fintype.sum_bool]
      dsimp only [bellPairFactors, stateAB, stateAC, startState]
      fin_cases j
      · exact (hj rfl).elim
      · change partyS univ bellAC 1 + partyS univ bellAB 1 = log 2
        rw [partyS_bellAC_one, partyS_bellAB_one, zero_add]
      · change partyS univ bellAC 2 + partyS univ bellAB 2 = log 2
        rw [partyS_bellAC_two, partyS_bellAB_two, add_zero]
    have hinf : ((univ : Finset (Fin 3)).erase 0).inf' hne (senderInfo bellStageJoint) = log 2 := by
      apply le_antisymm
      · have h1 : (1 : Fin 3) ∈ (univ : Finset (Fin 3)).erase 0 := by decide
        exact (inf'_le _ h1).trans_eq (hval 1 (by decide))
      · refine le_inf' hne _ fun j hj => ?_
        exact (hval j (mem_erase.mp hj).1).ge
    simpa only [hinf] using h

end BellSuperadditivity

section CollectiveInstrument

def symTwoQubit : Register (Bool → Bit) :=
  WithLp.toLp 2 fun w => if w false ≠ w true then (↑(√(2 : ℝ)) : ℂ)⁻¹ else 0

theorem symTwoQubit_unit : ‖symTwoQubit‖ = 1 := by
  have hsq : ‖symTwoQubit‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    let e : (Bit × Bit) ≃ (Bool → Bit) := {
      toFun := fun p b => if b then p.2 else p.1
      invFun := fun w => (w false, w true)
      left_inv := fun _ => by simp
      right_inv := fun w => by funext b; cases b <;> simp }
    rw [← e.sum_comp (fun w => ‖symTwoQubit w‖ ^ 2), Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    have hn : ‖((↑(√(2 : ℝ)) : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
        inv_pow, sq_sqrt (by norm_num)]
      norm_num
    have h00 : symTwoQubit (e (0, 0)) = 0 := by simp [symTwoQubit, e]
    have h11 : symTwoQubit (e (1, 1)) = 0 := by simp [symTwoQubit, e]
    have h01 : symTwoQubit (e (0, 1)) = (↑(√(2 : ℝ)) : ℂ)⁻¹ := by simp [symTwoQubit, e]
    have h10 : symTwoQubit (e (1, 0)) = (↑(√(2 : ℝ)) : ℂ)⁻¹ := by simp [symTwoQubit, e]
    rw [h00, h11, h01, h10, hn]
    norm_num
  nlinarith [norm_nonneg symTwoQubit]

def collectiveTwoCopy : Channel Bool (Register (Bool → Bit)) (Register (Bool → Bit)) where
  K b := if b then rankOne ℂ symTwoQubit symTwoQubit else 1 - rankOne ℂ symTwoQubit symTwoQubit
  complete := by
    let P := rankOne ℂ symTwoQubit symTwoQubit
    have hP := isStarProjection_rankOne_self (𝕜 := ℂ) symTwoQubit_unit
    have hsa : adjoint P = P := by
      rw [← star_eq_adjoint]
      exact hP.isSelfAdjoint
    have hidem : P.comp P = P := hP.isIdempotentElem
    rw [Fintype.sum_bool]
    change (adjoint P).comp P + (adjoint (1 - P)).comp (1 - P) = 1
    rw [hsa, map_sub, ContinuousLinearMap.adjoint_one, hsa]
    apply ContinuousLinearMap.ext
    intro x
    have hPx : P (P x) = P x := congrFun (congrArg DFunLike.coe hidem) x
    simp only [add_apply, comp_apply, sub_apply, one_apply_eq_self, map_sub, hPx]
    abel

def twoCopyW : DataSpace (Fin 3) Bool :=
  blockState (fun _ : Bool => initial 3)

def collRaw : DataSpace (Fin 3) Bool :=
  atSite (0 : Fin 3) (collectiveTwoCopy.K true) twoCopyW

def cfg2 (u v : Fin 3 → Bit) : Fin 3 → Bool → Bit :=
  fun i b => if b then v i else u i

theorem psi_initial3_apply (s : Fin 3 → Bit) :
    psi (initial 3) s =
      if (∃ i : Fin 3, s = excited i) then (↑(√(1 / (3 : ℝ))) : ℂ) else 0 := by
  rw [initial_vector (by decide : 0 < 3)]
  by_cases h : ∃ i : Fin 3, s = excited i
  · obtain ⟨i₀, rfl⟩ := h
    rw [ite_eq_left ⟨i₀, rfl⟩, blocks_sum_apply, sum_eq_single i₀]
    · simp
    · intro j _ hj
      have hne : excited i₀ ≠ excited j := fun he => by
        have := congrFun he j
        simp [excited, Pi.single_eq_of_ne hj] at this
      rw [PiLp.single_apply, ite_eq_right hne]
    · simp
  · rw [ite_eq_right h, blocks_sum_apply]
    refine sum_eq_zero fun j _ => ?_
    have hne : s ≠ excited j := fun he => h ⟨j, he⟩
    rw [PiLp.single_apply, ite_eq_right hne]

theorem collRaw_eval (u v : Fin 3 → Bit) (hu0 : u 0 = 0) (hv0 : v 0 = 1) :
    collRaw (cfg2 u v) =
      ((1 : ℂ) / 2) *
        (psi (initial 3) (Function.update u 0 0) * psi (initial 3) (Function.update v 0 1) +
         psi (initial 3) (Function.update u 0 1) * psi (initial 3) (Function.update v 0 0)) := by
  unfold collRaw
  have hK : collectiveTwoCopy.K true = rankOne ℂ symTwoQubit symTwoQubit := rfl
  rw [hK, atSite_apply, rankOne_apply]
  change (⟪symTwoQubit, fibre 0 twoCopyW (cfg2 u v)⟫_ℂ * symTwoQubit (cfg2 u v 0)) = _
  have hc0 : symTwoQubit (cfg2 u v 0) = (↑(√(2 : ℝ)) : ℂ)⁻¹ := by
    have hne : cfg2 u v 0 false ≠ cfg2 u v 0 true := by
      simp [cfg2, hu0, hv0]
    simp [symTwoQubit, hne]
  rw [hc0, PiLp.inner_apply]
  let e : (Bit × Bit) ≃ (Bool → Bit) := {
    toFun := fun p b => if b then p.2 else p.1
    invFun := fun w => (w false, w true)
    left_inv := fun _ => by simp
    right_inv := fun w => by funext b; cases b <;> simp }
  rw [← e.sum_comp (fun w => ⟪symTwoQubit w, fibre 0 twoCopyW (cfg2 u v) w⟫_ℂ),
    Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  have hfib (b0 b1 : Bit) :
      fibre 0 twoCopyW (cfg2 u v) (e (b0, b1)) =
        psi (initial 3) (Function.update u 0 b0) *
          psi (initial 3) (Function.update v 0 b1) := by
    change (∏ b : Bool, psi (initial 3) (fun i => Function.update (cfg2 u v) 0 (e (b0, b1)) i b)) = _
    rw [Fintype.prod_bool, mul_comm]
    congr 1 <;> refine congrArg (psi (initial 3)) (funext fun i => ?_)
    · by_cases hi : i = 0
      · subst i; simp [e]
      · simp [hi, cfg2]
    · by_cases hi : i = 0
      · subst i; simp [e]
      · simp [hi, cfg2]
  have hsym00 : symTwoQubit (e (0, 0)) = 0 := by simp [symTwoQubit, e]
  have hsym11 : symTwoQubit (e (1, 1)) = 0 := by simp [symTwoQubit, e]
  have hsym01 : symTwoQubit (e (0, 1)) = (↑(√(2 : ℝ)) : ℂ)⁻¹ := by simp [symTwoQubit, e]
  have hsym10 : symTwoQubit (e (1, 0)) = (↑(√(2 : ℝ)) : ℂ)⁻¹ := by simp [symTwoQubit, e]
  rw [hsym00, hsym11, hsym01, hsym10]
  simp only [RCLike.inner_apply, hfib, map_zero, mul_zero, zero_add, add_zero,
    map_inv₀, Complex.conj_ofReal]
  have hsq2 : ((↑(√(2 : ℝ)) : ℂ)⁻¹) * ((↑(√(2 : ℝ)) : ℂ)⁻¹) = (1 : ℂ) / 2 := by
    have h2ne : (↑(√(2 : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (by norm_num)).ne'
    have h2sq : (↑(√(2 : ℝ)) : ℂ) * (↑(√(2 : ℝ)) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    field_simp [h2ne]
    rw [sq]
    exact h2sq.symm
  linear_combination
    (psi (initial 3) (Function.update u 0 0) * psi (initial 3) (Function.update v 0 1) +
     psi (initial 3) (Function.update u 0 1) * psi (initial 3) (Function.update v 0 0)) * hsq2

def uExc1 : Fin 3 → Bit := excited 1
def uZero : Fin 3 → Bit := 0
def vExc0 : Fin 3 → Bit := excited 0
def vDouble : Fin 3 → Bit := fun i => if i = 0 ∨ i = 1 then 1 else 0

theorem not_excited_zero : ¬ ∃ i : Fin 3, (0 : Fin 3 → Bit) = excited i := by
  rintro ⟨i, hi⟩
  have := congrFun hi i
  simp [excited] at this

theorem not_excited_double : ¬ ∃ i : Fin 3, vDouble = excited i := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have := congrFun hi 1; simp [vDouble, excited] at this
  · have := congrFun hi 0; simp [vDouble, excited] at this
  · have := congrFun hi 0; simp [vDouble, excited] at this

theorem collRaw_z11 : collRaw (cfg2 uExc1 vExc0) = (1 : ℂ) / 6 := by
  rw [collRaw_eval uExc1 vExc0 (by decide) (by decide)]
  have h1 : Function.update uExc1 0 0 = excited 1 := by ext i; fin_cases i <;> rfl
  have h2 : Function.update vExc0 0 1 = excited 0 := by ext i; fin_cases i <;> rfl
  have h3 : Function.update uExc1 0 1 = vDouble := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3, psi_initial3_apply (excited 1), psi_initial3_apply (excited 0),
    psi_initial3_apply vDouble, ite_eq_left ⟨1, rfl⟩, ite_eq_left ⟨0, rfl⟩,
    ite_eq_right not_excited_double, zero_mul, add_zero]
  have h3sq : (↑(√(1 / (3 : ℝ))) : ℂ) * (↑(√(1 / (3 : ℝ))) : ℂ) = (1 : ℂ) / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination ((1 : ℂ) / 2) * h3sq

theorem collRaw_z22 : collRaw (cfg2 uZero vDouble) = (1 : ℂ) / 6 := by
  rw [collRaw_eval uZero vDouble (by decide) (by decide)]
  have h1 : Function.update uZero 0 0 = 0 := by ext i; fin_cases i <;> rfl
  have h2 : Function.update uZero 0 1 = excited 0 := by ext i; fin_cases i <;> rfl
  have h3 : Function.update vDouble 0 0 = excited 1 := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3, psi_initial3_apply 0, psi_initial3_apply (excited 0),
    psi_initial3_apply (excited 1), ite_eq_right not_excited_zero,
    ite_eq_left ⟨0, rfl⟩, ite_eq_left ⟨1, rfl⟩, zero_mul, zero_add]
  have h3sq : (↑(√(1 / (3 : ℝ))) : ℂ) * (↑(√(1 / (3 : ℝ))) : ℂ) = (1 : ℂ) / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination ((1 : ℂ) / 2) * h3sq

theorem collRaw_z12 : collRaw (cfg2 uExc1 vDouble) = 0 := by
  rw [collRaw_eval uExc1 vDouble (by decide) (by decide)]
  have h1 : Function.update vDouble 0 1 = vDouble := by ext i; fin_cases i <;> rfl
  have h2 : Function.update uExc1 0 1 = vDouble := by ext i; fin_cases i <;> rfl
  rw [h1, h2, psi_initial3_apply vDouble, ite_eq_right not_excited_double]
  ring

theorem collRaw_norm_pos : 0 < ‖collRaw‖ := by
  have hsq : (0 : ℝ) < ‖collRaw‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hle : ‖collRaw (cfg2 uExc1 vExc0)‖ ^ 2 ≤ ∑ z, ‖collRaw z‖ ^ 2 :=
      single_le_sum (fun z _ => sq_nonneg ‖collRaw z‖) (mem_univ (cfg2 uExc1 vExc0))
    have hpos : (0 : ℝ) < ‖collRaw (cfg2 uExc1 vExc0)‖ ^ 2 := by
      rw [collRaw_z11]
      norm_num
    exact hpos.trans_le hle
  nlinarith [norm_nonneg collRaw]

def collPost : DataSpace (Fin 3) Bool :=
  (Complex.ofReal (‖collRaw‖⁻¹)) • collRaw

theorem collective_outside_scope :
    0 < ‖collRaw‖ ^ 2 ∧ ‖collPost‖ = 1 ∧
      ∀ φ : Bool → Qubits (Fin 3), collPost ≠ collectKet φ := by
  have hpos := collRaw_norm_pos
  refine ⟨sq_pos_of_pos hpos, ?_, ?_⟩
  · unfold collPost
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · intro φ hEq
    have hdet_prod : collectKet φ (cfg2 uExc1 vExc0) * collectKet φ (cfg2 uZero vDouble) =
        collectKet φ (cfg2 uExc1 vDouble) * collectKet φ (cfg2 uZero vExc0) := by
      change (∏ b : Bool, φ b (fun i => cfg2 uExc1 vExc0 i b)) *
          (∏ b : Bool, φ b (fun i => cfg2 uZero vDouble i b)) =
        (∏ b : Bool, φ b (fun i => cfg2 uExc1 vDouble i b)) *
          (∏ b : Bool, φ b (fun i => cfg2 uZero vExc0 i b))
      simp only [Fintype.prod_bool, cfg2, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [← hEq] at hdet_prod
    have h11 : collPost (cfg2 uExc1 vExc0) = (Complex.ofReal (‖collRaw‖⁻¹)) * ((1 : ℂ) / 6) := by
      change (Complex.ofReal (‖collRaw‖⁻¹)) * collRaw (cfg2 uExc1 vExc0) = _
      rw [collRaw_z11]
    have h22 : collPost (cfg2 uZero vDouble) = (Complex.ofReal (‖collRaw‖⁻¹)) * ((1 : ℂ) / 6) := by
      change (Complex.ofReal (‖collRaw‖⁻¹)) * collRaw (cfg2 uZero vDouble) = _
      rw [collRaw_z22]
    have h12 : collPost (cfg2 uExc1 vDouble) = 0 := by
      change (Complex.ofReal (‖collRaw‖⁻¹)) * collRaw (cfg2 uExc1 vDouble) = 0
      rw [collRaw_z12, mul_zero]
    rw [h11, h22, h12, zero_mul] at hdet_prod
    have hne1 : (Complex.ofReal (‖collRaw‖⁻¹)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
    have hne2 : ((1 : ℂ) / 6) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero hne1 hne2) (mul_ne_zero hne1 hne2) hdet_prod

end CollectiveInstrument
end
end S7
