module

public import S7.Laboratory
public import S7.Target
public import S7.Tangent

/-! A direct LOCC bound without a finite Choi decomposition. A history
stores the local maps from all original inputs. Every internal node
extends just one local map. The subtree and the next site may depend on
the outcome. At a leaf the product maps act on W copies. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Real InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ}

def mixOutputs {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ρ : Ω → QState (OutSpace ι d)) : QState (OutSpace ι d) :=
  fun T => ∫ z, ρ z T ∂μ

inductive Adaptive (ι : Type) [Fintype ι] [DecidableEq ι] (n d : ℕ) :
    (ι → Lab n) → QState (OutSpace ι d) → Prop where
  | finish (A : Rows ι n d) : Adaptive ι n d (labOut A) (vectorState (resultKet A))
  | reject (L : ι → Lab n) : Adaptive ι n d L 0
  | measure {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : ι → Lab n}
      (i : ι) (M : LocalStep (L i) μ) (ρ : Ω → QState (OutSpace ι d))
      (out : ∀ z, Adaptive ι n d (updateLab L i M z) (ρ z))
      (int : ∀ T, Integrable (fun z => ρ z T) μ) :
      Adaptive ι n d L (mixOutputs μ ρ)

def targetTest (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  rankOne ℂ (target ι d) (target ι d)

theorem adaptive_pos {L : ι → Lab n} {ρ : QState (OutSpace ι d)}
    (h : Adaptive ι n d L ρ) {T : OutSpace ι d →L[ℂ] OutSpace ι d} (ht : 0 ≤ T) :
    0 ≤ ρ T := by
  induction h with
  | finish A => simpa using vector_mono (resultKet A) ht
  | reject => exact le_rfl
  | measure i M ρ out int ih => exact integral_nonneg ih

theorem adaptive_linear (hr : 3 ≤ Fintype.card ι) (hd : 0 < d)
    {L : ι → Lab n} {ρ : QState (OutSpace ι d)} (h : Adaptive ι n d L ρ)
    {t : ℝ} (ht : 0 < t) :
    let k := Fintype.card ι-2
    ((k:ℝ)+1)*t^k*((d:ℝ)*ρ (targetTest ι d)) ≤
      (Fintype.card ι:ℝ)^n * budget L + k*t^(k+1)*ρ 1 := by
  intro k
  have hp : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have hb (L : ι → Lab n) : 0 ≤ budget L := prod_nonneg fun _ _ => lab_nn _ hp
  have hk : 0 < k := by unfold k; omega
  induction h with
  | finish A =>
    rw [targetTest,output_overlap,output_trace]
    refine product_tangent hk (success_nn A) (by unfold ghzMass; positivity)
      (mul_nonneg (by positivity) (hb _)) ?_ ht
    rw [final_budget,show k+1 = Fintype.card ι-1 by unfold k; omega]
    exact record_bound hr hd A
  | reject L =>
    simp only [Pi.zero_apply,mul_zero,add_zero]
    exact mul_nonneg (by positivity) (hb L)
  | @measure Ω _ μ L i M ρ out int ih =>
    obtain ⟨hi,hu⟩ := step_budget L i M
    have hh := integral_mono (μ:=μ)
      (((int (targetTest ι d)).const_mul (d:ℝ)).const_mul (((k:ℝ)+1)*t^k))
      ((hi.const_mul ((Fintype.card ι:ℝ)^n)).add
        ((int 1).const_mul ((k:ℝ)*t^(k+1)))) ih
    simp only [Pi.add_apply] at hh
    rw [integral_add (hi.const_mul _) ((int 1).const_mul _)] at hh
    simp only [integral_const_mul] at hh
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _)

def FromW (n : ℕ) (ρ : QState (OutSpace ι d)) :=
  Adaptive ι n d (fun _ => labIn n) ρ

theorem adaptive_overlap (hr : 3 ≤ Fintype.card ι) (hd : 0 < d)
    {ρ : QState (OutSpace ι d)} (h : FromW n ρ) (hp : 0 < ρ 1) :
    ρ 1 * (ρ (targetTest ι d)/ρ 1)^(Fintype.card ι-1) ≤
      (Fintype.card ι:ℝ)^n / (d:ℝ)^(Fintype.card ι-1) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hv : 0 ≤ ρ (targetTest ι d) :=
    adaptive_pos h (isStarProjection_rankOne_self (𝕜:=ℂ) (target_unit hd)).nonneg
  let k := Fintype.card ι-2
  have hh : ρ 1 * ((d:ℝ)*ρ (targetTest ι d)/ρ 1)^(k+1) ≤ (Fintype.card ι:ℝ)^n := by
    apply restore_power hp (by positivity) (by positivity)
    intro t ht
    simpa only [initial_budget,mul_one] using adaptive_linear hr hd h ht
  rw [show k+1 = Fintype.card ι-1 by unfold k; omega,mul_div_assoc,mul_pow] at hh
  rw [le_div_iff₀ (by positivity)]
  simpa only [mul_comm,mul_assoc,mul_left_comm] using hh

end
end S7
