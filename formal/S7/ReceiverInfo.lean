module

public import S7.Recorded
public import S7.Program

/-! Equation (31) for one party, with the same channel before and
after conditioning on the earlier outcomes. This supplies the dpi
field of Program from Kraus and ensemble data. All entropies use nats. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

/-- The first four entries are the initial marginal entropy, the conditional
loss at this party's own measurement, the classical mutual information
and the average residual entropy given its own record. The last three track the marginal record
entropy and the cumulative record entropies immediately before and after the step. -/
inductive ReceiverInfo : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | fromChannel {H G I J X Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y]
      (D : Channel X H G) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
      (P : Y → EigenData H I) (Q : EigenData H I) (hm : meanOf p P Q)
      (hP : ∀ y, obs (P y) 1 = 1)
      (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (q : Y → X → ℝ) (hq : ∀ y x, 0 ≤ q y x)
      (V : X → EigenData G J) (U : Y → X → EigenData G J)
      (hv : splitsAs D Q w V) (hu : ∀ y, splitsAs D (P y) (q y) (U y))
      (nv : ∀ x, obs (V x) 1 = 1) (nu : ∀ y x, obs (U y x) 1 = 1) :
      ReceiverInfo (vEntropy Q)
        (∑ y, p y*(vEntropy (P y) - ∑ x, q y x*vEntropy (U y x)))
        (shannon w - ∑ y, p y*shannon (q y)) (∑ x, w x*vEntropy (V x))
        (shannon w) (shannon p) (shannon (fun z : Y × X => p z.1 * q z.1 z.2))

theorem measured_dpi {a d c s u b t : ℝ} (h : ReceiverInfo a d c s u b t) : c + s ≤ a - d := by
  cases h with
  | fromChannel D p hp hn P Q hm hP w hw q hq V U hv hu nv nu =>
    have h1 := recorded_output hw hv
    have h2 := fun y => recorded_output (hq y) (hu y)
    have hm' : meanOf p (fun y => cq (q y) (hq y) (U y)) (cq w hw V) := by
      intro T
      simp only [h1,h2,Function.comp_apply]
      exact hm _
    have hh := holevo_dpi (record D) hp hm hm' h2
    rw [cq_entropy w hw V nv] at hh
    simp only [fun y => cq_entropy (q y) (hq y) (U y) (nu y),mul_add,sum_add_distrib] at hh
    simp only [mul_sub,sum_sub_distrib]
    linarith only [hh]

variable {ι κ : Type} [DecidableEq ι] [Fintype κ]

theorem measured_program {P : Finset ι} {w : κ → ℝ} {a D : κ → ι → ℝ}
    {X : κ → Collection ι} (H : ℝ) (R h : ι → ℝ) (c s : κ → ι → ℝ)
    (hn : ∀ k, 0 ≤ w k) (hrun : ∀ k, Trial P (a k) (X k) (D k))
    (chain : (∑ i ∈ P, h i)-H = ∑ k, w k*∑ i ∈ P, c k i)
    (data : ∀ k, ∀ i ∈ P, ∃ u b t, ReceiverInfo (partyS P (a k) i) (D k i) (c k i) (s k i) u b t)
    (feas : ∀ j ∈ P, H-h j+mix w X (ent P j)-(∑ k, w k*s k j) ≤ ∑ i ∈ P.erase j, R i) :
    Flow P (mix w (fun k => evalAt (a k))) (mix w X) (H-∑ i ∈ P, R i) :=
  Flow.joint (p := {
    H := H, R := R, h := h, c := c, s := s, nn := hn, run := hrun, chain := chain
    dpi := fun k i hi => by obtain ⟨_,_,_,hh⟩ := data k i hi; exact measured_dpi hh
    feasible := feas })

end
end S7
