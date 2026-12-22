module

public import S7.KrausRows
public import S7.SalekWinter
public import S7.PartySpace

/-! Proposition 10 with an operator inequality, the subnormalized
postmeasurement density, and conditional squared fidelity. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace ContinuousLinearMap
noncomputable section
variable {Z : Type} [Fintype Z] {p n d : ℕ}

abbrev RecordMap (p n d : ℕ) := DataSpace (Fin p) (Fin n) →L[ℂ] OutSpace (Fin p) d

def successDensity (K : Z → RecordMap p n d) :=
  ∑ z, rankOne ℂ (K z (inputW p n)) (K z (inputW p n))

def eventProbability (K : Z → RecordMap p n d) := trState (successDensity K) 1

def eventConditional (K : Z → RecordMap p n d) :=
  (↑(eventProbability K)⁻¹ : ℂ) • successDensity K

def conditionalSquared (K : Z → RecordMap p n d) :=
  trState (eventConditional K) (targetTest (Fin p) d)

theorem success_density_obs (K : Z → RecordMap p n d)
    (M : OutSpace (Fin p) d →L[ℂ] OutSpace (Fin p) d) :
    trState (successDensity K) M = ∑ z, vectorState (K z (inputW p n)) M := by
  rw [successDensity,trState_finset_sum]
  simp_rw [trace_pure]

theorem event_normalized {K : Z → RecordMap p n d} (hp : 0 < eventProbability K) :
    0 ≤ eventConditional K ∧ trState (eventConditional K) 1 = 1 := by
  constructor
  · unfold eventConditional
    apply smul_op_nonneg (inv_pos.mpr hp).le
    apply sum_nonneg
    intro z _
    rw [nonneg_iff_isPositive]
    exact isPositive_rankOne_self _
  unfold eventConditional
  rw [trState_smul_real]
  exact inv_mul_cancel₀ hp.ne'

theorem event_mass (hp : 0 < p) {K : Z → RecordMap p n d}
    {L : Z → Fin p → Wire (QWord n) (Fin d)}
    (h : ∀ z, ProductAction (K z) (L z)) :
    eventProbability K = prob (fun z => physicalRows (L z)) ∧
    conditionalSquared K = fidelity (fun z => physicalRows (L z)) := by
  have he (z : Z) := physical_ket hp (h z)
  have hh : eventProbability K = prob (fun z => physicalRows (L z)) := by
    rw [eventProbability,success_density_obs,prob]
    exact sum_congr rfl (fun z _ => by rw [he,output_trace])
  refine ⟨hh,?_⟩
  rw [conditionalSquared,eventConditional,trState_smul_real,success_density_obs,hh,
    fidelity,div_eq_inv_mul]
  exact congrArg _ (sum_congr rfl (fun z _ => by rw [he,targetTest,output_overlap]))

theorem product_event_bound (hp : 3 ≤ p) (hd : 0 < d) {K : Z → RecordMap p n d}
    {L : Z → Fin p → Wire (QWord n) (Fin d)}
    (h : ∀ z, ProductAction (K z) (L z))
    (ht : ∑ z, (adjoint (K z)).comp (K z) ≤ 1) (hs : 0 < eventProbability K) :
    eventProbability K * conditionalSquared K ^ (p-1) ≤
      (p:ℝ)^n/(d:ℝ)^(p-1) := by
  obtain ⟨hP,hF⟩ := event_mass (by omega) h
  rw [hP,hF]
  rw [hP] at hs
  simpa only [Fintype.card_fin] using product_overlap
    (ι:=Fin p) (by simpa using hp) hd _ (tni_columns h ht) hs

def tensorRecords (L : Z → Fin p → Register (QWord n) →L[ℂ] Register (Fin d)) :
    Z → RecordMap p n d :=
  fun z => piTensorOp (α:=fun _ => QWord n) (β:=fun _ => Fin d) (L z)

omit [Fintype Z] in
theorem tensor_record_action (L : Z → Fin p → Register (QWord n) →L[ℂ] Register (Fin d))
    (z : Z) : ProductAction (tensorRecords L z) (fun i => (L z i).toLinearMap) :=
  fun x => piOp_ket (α:=fun _ => QWord n) (β:=fun _ => Fin d) (L z) x

theorem finite_product_overlap (hp : 3 ≤ p) (hd : 0 < d)
    (L : Z → Fin p → Register (QWord n) →L[ℂ] Register (Fin d))
    (ht : ∑ z, (adjoint (tensorRecords L z)).comp (tensorRecords L z) ≤ 1)
    (hs : 0 < eventProbability (tensorRecords L)) :
    0 ≤ eventConditional (tensorRecords L) ∧ trState (eventConditional (tensorRecords L)) 1 = 1 ∧
    eventProbability (tensorRecords L) * conditionalSquared (tensorRecords L) ^ (p-1) ≤
      (p:ℝ)^n / (d:ℝ)^(p-1) :=
  ⟨(event_normalized hs).1,(event_normalized hs).2,
    product_event_bound hp hd (tensor_record_action L) ht hs⟩

end
end S7
