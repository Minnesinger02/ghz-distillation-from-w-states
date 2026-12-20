module

public import S7.Spectral

/-! The decoding estimate in Lemma 3 for finite pure-state ensembles of
each receiver marginal. Supply the eigendata of each word and of their
average. The decoder and one common permutation are existential outputs. -/
@[expose] public section
namespace S7
open Finset InnerProductSpace Equiv
open scoped InnerProductSpace
noncomputable section

variable {E W B K J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype W] {m n : ℕ}

def ensemble (p : Fin n → ℝ) (u : Fin n → E) : (E →L[ℂ] E) →+ ℝ where
  toFun := fun A => ∑ i, p i * vectorState (u i) A
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add,sum_add_distrib]

def meanState (s : W → (E →L[ℂ] E) →+ ℝ) : (E →L[ℂ] E) →+ ℝ where
  toFun := fun T => avg (fun w => s w T)
  map_zero' := by simp [avg]
  map_add' := by intro x y; simp [avg,sum_add_distrib,add_div]

/-- Weights of the conditional states are listed in nondecreasing
order and can include zeros. Only the rank-one quadratic forms of
the spectral expansion of the mean state are required. -/
structure Flags (W E : Type) [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n m : ℕ) where
  p : W → Fin n → ℝ
  u : W → Fin n → E
  nn : ∀ w i, 0 ≤ p w i
  norm : ∀ w, ∑ i, p w i = 1
  sorted : ∀ w, Monotone (p w)
  unit : ∀ w i, ‖u w i‖ = 1
  q : Fin m → ℝ
  v : OrthonormalBasis (Fin m) ℂ E
  expansion : ∀ x, meanState (fun w => ensemble (p w) (u w)) (rankOne ℂ x x) =
    ∑ k, q k * ‖⟪v k,x⟫_ℂ‖^2

def wordState (F : Flags W E n m) (w : W) := ensemble (F.p w) (F.u w)
def lowTail (F : Flags W E n m) (a : ℝ) :=
  avg fun w => ∑ i, F.p w i * rejected F.v F.q (Real.exp (-a)*F.p w i) (F.u w i)

omit [FiniteDimensional ℂ E] in
theorem word_mono (F : Flags W E n m) (w : W) : Monotone (wordState F w) :=
  fun _ _ h => sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (vector_mono (F.u w i) h) (F.nn w i)

omit [FiniteDimensional ℂ E] in
theorem word_norm (F : Flags W E n m) (w : W) : wordState F w 1 = 1 := by
  have he (i) : vectorState (F.u w i) 1 = 1 := by
    change (⟪F.u w i,F.u w i⟫_ℂ).re = 1
    rw [inner_self_eq_norm_sq_to_K,F.unit]; simp
  change ∑ i, F.p w i * vectorState (F.u w i) 1 = 1
  simp only [he,mul_one,F.norm]

variable [CompleteSpace E]

theorem flag_tests (F : Flags W E n m) (a : ℝ) :
    ∃ T : Tests W (E →L[ℂ] E), T.state = wordState F ∧ T.miss = lowTail F a ∧
      T.falseAlarm = Real.exp (-a) := by
  classical
  let δ := Real.exp (-a)
  let P := fun w i => cutoff F.v F.q (δ*F.p w i)
  have hd := (Real.exp_pos (-a)).le
  have hp (w) : Monotone (P w) := fun _ _ h => cutoff_mono _ _
    (mul_le_mul_of_nonneg_left (F.sorted w h) hd)
  have hcut (w i) (x : E) (hx : x ∈ P w i) (hu : ‖x‖ = 1) :
      meanState (wordState F) (rankOne ℂ x x) ≤ δ*F.p w i :=
    (F.expansion x).le.trans (cutoff_mass _ _ _ x hx hu)
  choose S herr hmass using (fun w => ordered_projection (P w) (hp w) (F.u w)
    (F.p w) (F.nn w) (F.norm w) (meanState (wordState F)) hd (hcut w))
  refine ⟨{
    Q := fun w => (S w).starProjection
    state := wordState F
    pos := fun _ => isStarProjection_starProjection.nonneg
    le := fun _ => isStarProjection_starProjection.le_one
    mono := word_mono F
    norm := word_norm F
    miss := lowTail F a
    falseAlarm := δ
    alphaBound := ?_
    betaBound := hmass
  },rfl,rfl,rfl⟩
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  change (∑ i, F.p w i * vectorState (F.u w i) (1-(S w).starProjection)) ≤ _
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.nn w i)
  rw [vector_miss]
  exact (herr w i).trans_eq (cutoff_error _ _ _ _)

theorem flag_decoder [DecidableEq W] [Fintype B] [Fintype J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (F : J → Flags W E n m) (a : J → ℝ) (u : B × K ↪ W) :
    ∃ (σ : Perm W) (Λ : B → J → K → (E →L[ℂ] E)),
      (∀ b j k, 0 ≤ Λ b j k) ∧ (∀ b j, ∑ k, Λ b j k = 1) ∧
      (∑ b, ∑ j, ∑ k, wordState (F j) (σ (u (b,k))) (1-Λ b j k)) ≤
        (Fintype.card B:ℝ) * ∑ j, (Fintype.card K:ℝ) *
          (2*lowTail (F j) (a j) + 4*((Fintype.card K:ℝ)-1)*
            (Real.exp (-a j)/(1-(Fintype.card W:ℝ)⁻¹))) := by
  have : ∀ A : E →L[ℂ] E, Finite (spectrum ℝ A) := fun A =>
    Set.finite_coe_iff.mpr (operator_finite A)
  choose T hT hm hf using (fun j => flag_tests (F j) (a j))
  have H := common_partition T (fun b k => u (b,k))
    (fun _ _ _ he => (Prod.mk.inj (u.injective he)).2)
  simpa only [hT,fee,hm,hf] using H

end
end S7
