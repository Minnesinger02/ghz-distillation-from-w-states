module

public import S7.WeightedStage

/-! Finite recursion on weighted physical classes. Parallel addition and
nonnegative scalar multiplication permit independent factors from different
outcomes to be paired in a later joint program. No qubit representation is
part of the rules for an instrument, a pool, or its allowed transitions. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000


inductive PoolRun (r : ℕ) : Pool r → Pool r → ℝ → Prop where
  | empty : PoolRun r 0 0 0
  | hold {I : Type} [Fintype I] (φ : I → PhysFactor r) :
      PoolRun r (stock φ) (stock φ) 0
  | discard {I : Type} [Fintype I] (φ : I → PhysFactor r) :
      PoolRun r (stock φ) 0 0
  | localIso {I : Type} [Fintype I] (φ : I → PhysFactor r)
      {E : I → Fin r → Type}
      [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
      [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
      (U : ∀ f i, Register ((φ f).D i) →ₗᵢ[ℂ] E f i) :
      PoolRun r (stock φ) (stock fun f => isoPhysFactor (φ f) (U f)) 0
  | stage {F : Type} [Fintype F] [DecidableEq F] (φ : F → PhysFactor r)
      {X E : F → Fin r → Type}
      [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
      [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
      [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
      (M : ∀ f i, Channel (X f i) (Register ((φ f).D i)) (E f i)) (code : Bool) :
      PoolRun r (stock φ) (residualPool φ M) (jointCredit φ M code)
  | scale {p q : Pool r} {g : ℝ} (w : ℝ) (hw : 0 ≤ w) (h : PoolRun r p q g) :
      PoolRun r (w • p) (w • q) (w*g)
  | add {p q u v : Pool r} {g t : ℝ} (h : PoolRun r p q g) (k : PoolRun r u v t) :
      PoolRun r (p+u) (q+v) (g+t)
  | next {p q u : Pool r} {g t : ℝ} (h : PoolRun r p q g) (k : PoolRun r q u t) :
      PoolRun r p u (g+t)

variable {r : ℕ} {p q : Pool r} {g : ℝ}

theorem pool_bound (hr : 2 ≤ r) (h : PoolRun r p q g) : PoolBound p q g := by
  classical
  have nn {I : Type} [Fintype I] (φ : I → PhysFactor r) : 0 ≤ stock φ outsideW :=
    sum_nonneg fun _ _ => outsideW_nonneg _
  have hr' : 2 ≤ (univ : Finset (Fin r)).card := by simpa using hr
  induction h with
  | empty => simp [PoolBound]
  | hold φ => exact ⟨nn φ,nn φ,fun h => ⟨h,by simp⟩⟩
  | discard φ =>
    refine ⟨nn φ,le_rfl,fun h => ⟨rfl,?_⟩⟩
    rw [zero_mul,Pi.zero_apply,zero_add]
    exact physValue_sum φ ((outside_sum_zero φ).mp h) fun s _ =>
      sum_nonneg fun i _ => potential_nonneg hr' (s i).valid.nn (s i).valid.norm
  | localIso φ U =>
    refine ⟨nn φ,nn _,?_⟩
    intro h
    have hk := (outside_sum_zero φ).mp h
    constructor
    · refine (outside_sum_zero _).mpr fun f => ?_
      obtain ⟨s,hs⟩ := hk f
      exact ⟨s,isoPhysFactor_representable hs (U f)⟩
    rw [zero_mul,zero_add]
    exact physValue_sum φ hk fun s hs => sum_le_sum fun f _ =>
      physValue_le hr (isoPhysFactor_representable (hs f) (U f))
  | stage φ M code => exact weighted_stage φ M hr code
  | @scale p q g w hw _ ih =>
    obtain ⟨a,b,h⟩ := ih
    simp only [PoolBound,Pi.smul_apply,smul_eq_mul]
    refine ⟨mul_nonneg hw a,mul_nonneg hw b,?_⟩
    rcases hw.eq_or_lt with he|hp
    · simp [← he]
    intro h0
    obtain ⟨hu,hv⟩ := h ((mul_eq_zero.mp h0).resolve_left hp.ne')
    exact ⟨by rw [hu,mul_zero],by
      rw [mul_assoc,← mul_add]
      exact mul_le_mul_of_nonneg_left hv hw⟩
  | add _ _ ih ik =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,k⟩ := ik
    refine ⟨add_nonneg a c,add_nonneg b d,?_⟩
    simp only [Pi.add_apply]
    intro h0
    obtain ⟨h₁,h₂⟩ := h (by linarith)
    obtain ⟨h₃,h₄⟩ := k (by linarith)
    exact ⟨by rw [h₁,h₃,add_zero],by linarith⟩
  | next _ _ ih ik =>
    obtain ⟨a,_,h⟩ := ih
    obtain ⟨_,b,k⟩ := ik
    refine ⟨a,b,fun h0 => ?_⟩
    obtain ⟨h₁,h₂⟩ := h h0
    obtain ⟨h₃,h₄⟩ := k h₁
    exact ⟨h₃,by linarith⟩

theorem pool_initial_bound (hr : 2 ≤ r) {I : Type} [Fintype I]
    {φ : I → PhysFactor r} {s : I → PhaseState (Fin r)}
    (hs : ∀ i, WRepresentable (φ i) (s i)) (h : PoolRun r (stock φ) 0 g) :
    g * log 2 ≤ ∑ i, potential univ (s i).a := by
  have hh := ((pool_bound hr h).2.2 ((outside_sum_zero φ).mpr (fun i => ⟨_,hs i⟩))).2
  rw [Pi.zero_apply,add_zero] at hh
  exact hh.trans (sum_le_sum fun i _ => physValue_le hr (hs i))

end
end S7
