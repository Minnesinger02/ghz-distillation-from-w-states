module

public import S7.PhysicalValue

/-! A pool is a finite weighted collection evaluated on arbitrary real test
functions of one physical factor. Equality tests all classes, including
singletons. Born weights in the output are joint, before any regrouping. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000


abbrev Pool (r : ℕ) := (PhysFactor r → ℝ) → ℝ

def stock {r : ℕ} {I : Type} [Fintype I] (φ : I → PhysFactor r) : Pool r :=
  fun f => ∑ i, f (φ i)

def PoolBound {r : ℕ} (p q : Pool r) (g : ℝ) :=
  0 ≤ p outsideW ∧ 0 ≤ q outsideW ∧
  (p outsideW = 0 → q outsideW = 0 ∧ g * log 2 + q physValue ≤ p physValue)

variable {r : ℕ} {F : Type} [Fintype F] [DecidableEq F] (φ : F → PhysFactor r)
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i))

def residualPool : Pool r := fun f =>
  ∑ x, (physStage φ M).P x * ∑ k, f (physPost (φ k) (M k) (fun j => x j k))

def jointCredit (code : Bool) := if code then swOptBits (physStage φ M) else 0

theorem weighted_stage (hr : 2 ≤ r) (code : Bool) :
    PoolBound (stock φ) (residualPool φ M) (jointCredit φ M code) := by
  let S := physStage φ M
  refine ⟨sum_nonneg (fun _ _ => outsideW_nonneg _),
    sum_nonneg (fun x _ => mul_nonneg (S.nn x)
      (sum_nonneg (fun _ _ => outsideW_nonneg _))),?_⟩
  intro h
  have hφ := (outside_sum_zero φ).mp h
  choose s hs using hφ
  constructor
  · obtain ⟨y,hy,_⟩ := physStage_potential_step hr φ s hs M
    refine sum_eq_zero fun x _ => ?_
    rcases (S.nn x).eq_or_lt with hx|hx
    · exact mul_eq_zero_of_left hx.symm _
    exact mul_eq_zero_of_right _ (sum_eq_zero fun k _ =>
      (outsideW_zero _).mpr ⟨y x k,hy x hx k⟩)
  refine physValue_sum φ ((outside_sum_zero φ).mp h) fun u hu => ?_
  obtain ⟨y,hy,ha,hc⟩ := physStage_potential_step hr φ u hu M
  have hnext : residualPool φ M physValue ≤
      ∑ x, S.P x * ∑ k, potential univ (y x k).a := by
    refine sum_le_sum fun x _ => ?_
    rcases (S.nn x).eq_or_lt with hx|hx
    · change S.P x * _ ≤ S.P x * _
      rw [← hx,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => physValue_le hr (hy x hx k)) hx.le
  cases code with
  | false =>
    rw [jointCredit,ite_eq_right (by decide),zero_mul,zero_add]
    exact hnext.trans ha
  | true =>
    rw [jointCredit,ite_eq_left rfl,swOptBits,div_mul_cancel₀ _ log_two_pos.ne']
    exact (add_le_add le_rfl hnext).trans hc

end
end S7
