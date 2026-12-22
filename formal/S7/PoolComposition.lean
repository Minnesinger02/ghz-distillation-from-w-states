module

public import S7.WeightedRecursion

/-! Composition of weighted continuations, including zero-probability
histories and factors left untouched by the current joint instrument. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {r : ℕ} {I F U : Type} [Fintype I] [Fintype F] [Fintype U]

omit [Fintype I] in
theorem pool_sum (s : Finset I) (p q : I → Pool r) (g : I → ℝ)
    (h : ∀ i, PoolRun r (p i) (q i) (g i)) :
    PoolRun r (∑ i ∈ s, p i) (∑ i ∈ s, q i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (PoolRun.empty (r:=r))
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem pool_branches (p : I → Pool r) (w g : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → PoolRun r (p i) 0 (g i)) :
    PoolRun r (∑ i, w i • p i) 0 (∑ i, w i * g i) := by
  have hh (i) : PoolRun r (w i • p i) 0 (w i * g i) := by
    rcases (hw i).eq_or_lt with hz|hp
    · rw [← hz,zero_smul,zero_mul]
      exact .empty
    simpa only [smul_zero] using PoolRun.scale (w i) hp.le (h i hp)
  simpa only [sum_const_zero] using
    pool_sum univ (fun i => w i • p i) (fun _ => 0) (fun i => w i*g i) hh

theorem stock_split (φ : I → PhysFactor r) (e : F ⊕ U ≃ I) :
    stock φ = stock (fun f => φ (e (.inl f))) + stock (fun u => φ (e (.inr u))) := by
  funext t
  change (∑ i, t (φ i)) = _
  rw [← e.sum_comp (fun i => t (φ i)),Fintype.sum_sum_type]
  rfl

theorem stock_discard [DecidableEq I] (φ : I → PhysFactor r) (S : Finset I) {g : ℝ}
    (h : PoolRun r (stock (fun i : {i // i ∈ S} => φ i.1)) 0 g) :
    PoolRun r (stock φ) 0 g := by
  let ψ := fun i : {i // i ∈ Sᶜ} => φ i.1
  have he : stock φ = stock (fun i : {i // i ∈ S} => φ i.1) + stock ψ := by
    funext t
    simp only [stock,Pi.add_apply,ψ]
    rw [sum_coe_sort S (fun i => t (φ i)),sum_coe_sort Sᶜ (fun i => t (φ i)),sum_add_sum_compl]
  rw [he]
  simpa only [add_zero] using h.add (PoolRun.discard ψ)

variable [DecidableEq F] (φ : I → PhysFactor r) (e : F ⊕ U ≃ I)
    {X E : F → Fin r → Type}
    [∀ f i, Fintype (X f i)] [∀ f i, DecidableEq (X f i)]
    [∀ f i, NormedAddCommGroup (E f i)] [∀ f i, InnerProductSpace ℂ (E f i)]
    [∀ f i, CompleteSpace (E f i)] [∀ f i, FiniteDimensional ℂ (E f i)]
    (M : ∀ f i, Channel (X f i) (Register ((φ (e (.inl f))).D i)) (E f i))

theorem pool_continuation (code : Bool) (g : (∀ i, ∀ f, X f i) → ℝ)
    (h : ∀ x, 0 < (physStage (fun f => φ (e (.inl f))) M).P x →
      PoolRun r (stock (Sum.elim
        (fun f => physPost (φ (e (.inl f))) (M f) (fun i => x i f))
        (fun u => φ (e (.inr u))))) 0 (g x)) :
    PoolRun r (stock φ) 0 (jointCredit (fun f => φ (e (.inl f))) M code +
      ∑ x, (physStage (fun f => φ (e (.inl f))) M).P x*g x) := by
  let ψ := fun f => φ (e (.inl f))
  let χ := fun u => φ (e (.inr u))
  let S := physStage ψ M
  let p := fun x : ∀ i, ∀ f, X f i => stock
    (Sum.elim (fun f => physPost (ψ f) (M f) (fun j => x j f)) χ)
  have hp : (∑ x, S.P x • p x) = residualPool ψ M + stock χ := by
    funext t
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,p,stock,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib]
    rw [← sum_mul,S.total,one_mul]
    rfl
  have ha := pool_branches p S.P g S.nn h
  rw [hp] at ha
  have hb := (PoolRun.stage ψ M code).add (PoolRun.hold χ)
  rw [add_zero] at hb
  rw [stock_split φ e]
  exact hb.next ha

end
end S7
