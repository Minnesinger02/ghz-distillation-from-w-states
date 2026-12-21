module

public import S7.Converse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A local laboratory stores the columns of its accumulated Kraus
operator. Its output alphabet can change after every outcome. -/
@[expose] public section
namespace S7
open MeasureTheory Finset
noncomputable section

structure Lab (n : ℕ) where
  basis : Type
  fin : Fintype basis
  col : Word n → basis → ℂ
attribute [instance] Lab.fin

def colMass {X : Type} [Fintype X] (v : X → ℂ) := ∑ i, ‖v i‖^2

variable {ι Ω : Type} [Fintype ι] {n d : ℕ}

def labIn (n : ℕ) : Lab n :=
  ⟨Word n,inferInstance,fun w v => if w = v then 1 else 0⟩

def labOut (A : Rows ι n d) (i : ι) : Lab n :=
  ⟨Fin d,inferInstance,fun w k => A i k w⟩

def labBudget (r : ℝ) (L : Lab n) := ∑ w, mass r w * colMass (L.col w)
def budget (L : ι → Lab n) := ∏ i, labBudget (Fintype.card ι) (L i)

theorem lab_nn (L : Lab n) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ labBudget r L :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nn hr _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem initial_budget [Nonempty ι] (n : ℕ) : budget (fun _ : ι => labIn n) = 1 := by
  have hp : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he (w : Word n) : colMass ((labIn n).col w) = 1 := by
    change (∑ v : Word n, ‖(if w = v then (1:ℂ) else 0)‖^2) = 1
    rw [sum_eq_single w] <;> simp_all only [ite_true,norm_one,one_pow,mem_univ,not_true_eq_false,
      IsEmpty.forall_iff,forall_const]
    intro v hv
    simp [Ne.symm hv]
  simp only [budget,labBudget,he,mul_one,mass_total n hp,prod_const_one]

theorem final_budget (A : Rows ι n d) : budget (labOut A) = refMass A := by
  unfold budget refMass
  refine prod_congr rfl fun i _ => ?_
  change ∑ w, mass (Fintype.card ι) w * ∑ k, ‖A i k w‖^2 = _
  unfold energy
  simp_rw [mul_sum]
  rw [sum_comm]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- A refined local instrument with a density of Kraus maps. Counting
measure gives the discrete case. Missing mass is a rejected event. -/
structure LocalStep (L : Lab n) (μ : Measure Ω) where
  out : Ω → Type
  fin : ∀ z, Fintype (out z)
  K : ∀ z, (L.basis → ℂ) →ₗ[ℂ] (out z → ℂ)
  measurableMass : ∀ x, Integrable (fun z => @colMass (out z) (fin z) (K z x)) μ
  contract : ∀ x, (∫ z, @colMass (out z) (fin z) (K z x) ∂μ) ≤ colMass x

def postLab {L : Lab n} (M : LocalStep L μ) (z : Ω) : Lab n :=
  ⟨M.out z,M.fin z,fun w => M.K z (L.col w)⟩

theorem local_budget {L : Lab n} (M : LocalStep L μ) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun z => labBudget r (postLab M z)) μ ∧
    (∫ z, labBudget r (postLab M z) ∂μ) ≤ labBudget r L := by
  let f := fun w z => mass r w * colMass ((postLab M z).col w)
  have hi (w) (_ : w ∈ univ) : Integrable (f w) μ :=
    (M.measurableMass (L.col w)).const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  change (∫ z, ∑ w, f w z ∂μ) ≤ _
  rw [integral_finsetSum _ hi]
  refine sum_le_sum fun w _ => ?_
  unfold f
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (M.contract _) (mass_nn hr _)

variable [DecidableEq ι]

def updateLab (L : ι → Lab n) (i : ι) (M : LocalStep (L i) μ) (z : Ω) :=
  Function.update L i (postLab M z)

theorem step_budget (L : ι → Lab n) (i : ι) (M : LocalStep (L i) μ) :
    Integrable (fun z => budget (updateLab L i M z)) μ ∧
    (∫ z, budget (updateLab L i M z) ∂μ) ≤ budget L := by
  have : Nonempty ι := ⟨i⟩
  let r := (Fintype.card ι:ℝ)
  have hp : 1 ≤ r := by unfold r; exact_mod_cast Fintype.card_pos
  let B := ∏ j ∈ univ.erase i, labBudget r (L j)
  have he (z) : budget (updateLab L i M z) = labBudget r (postLab M z)*B := by
    rw [budget,← mul_prod_erase _ _ (mem_univ i)]
    simp only [updateLab,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  obtain ⟨hi,hu⟩ := local_budget M hp
  refine ⟨hi.mul_const _,?_⟩
  rw [integral_mul_const,budget,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_mul_of_nonneg_right hu (prod_nonneg fun _ _ => lab_nn _ hp)

end
end S7
