module

public import S7.Sampling
public import S7.POVM

/-! One permutation for all receivers. The effect bounds are operator
inequalities. An additive, monotone functional is used for each state. -/
@[expose] public section
namespace S7
open Finset Equiv
noncomputable section

variable {A W K J B : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype J] [Fintype B]

structure Tests (W A : Type) [Fintype W] [CStarAlgebra A] [PartialOrder A] where
  Q : W → A
  state : W → A →+ ℝ
  pos : ∀ w, 0 ≤ Q w
  le : ∀ w, Q w ≤ 1
  mono : ∀ w, Monotone (state w)
  norm : ∀ w, state w 1 = 1
  miss : ℝ
  falseAlarm : ℝ
  alphaBound : avg (fun w => state w (1-Q w)) ≤ miss
  betaBound : ∀ v, avg (fun w => state w (Q v)) ≤ falseAlarm

def fee (T : Tests W A) (m : ℕ) := 2*T.miss +
  4*((m:ℝ)-1)*(T.falseAlarm/(1-(Fintype.card W:ℝ)⁻¹))

def price (T : Tests W A) (u : K → W) (k : K) :=
  2*T.state (u k) (1-T.Q (u k)) +
  4*(∑ l ∈ univ.erase k, T.state (u k) (T.Q (u l)))

omit [StarOrderedRing A] in
theorem price_avg (T : Tests W A) (u : K → W) (hu : Function.Injective u) (k : K) :
    avg (fun σ : Perm W => price T (σ ∘ u) k) ≤ fee T (Fintype.card K) := by
  have h1 := (perm_one (u k) (fun w => T.state w (1-T.Q w))).le.trans T.alphaBound
  have h2 (l : K) (hl : l ∈ univ.erase k) :=
    perm_pair (hu.ne (mem_erase.mp hl).1.symm) (fun w v => T.state w (T.Q v))
      (fun w v => (map_zero (T.state w)).ge.trans (T.mono w (T.pos v))) T.betaBound
  have h3 := sum_le_sum h2
  rw [sum_avg (univ.erase k) (fun (σ : Perm W) l => T.state (σ (u k)) (T.Q (σ (u l)))),
    sum_const,card_erase_of_mem (mem_univ k),card_univ,nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card K from Fintype.card_pos),Nat.cast_one] at h3
  unfold price fee avg
  simp only [Function.comp_apply,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  rw [mul_assoc (4:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (by norm_num))

omit [DecidableEq W] in
theorem decision_bound [∀ a : A, Finite (spectrum ℝ a)] (T : Tests W A) (u : K → W) :
    ∃ E : K → A, (∀ k, 0 ≤ E k) ∧ ∑ k, E k = 1 ∧
      ∀ k, T.state (u k) (1-E k) ≤ price T u k := by
  obtain ⟨E,hE,hs,he⟩ := pgm_bound (fun k => T.Q (u k)) (fun k => T.pos _)
    (fun k => T.le _) (Set.finite_coe_iff.mp (inferInstance : Finite _))
  refine ⟨E,hE,hs,fun k => (T.mono (u k) (he k)).trans_eq ?_⟩
  have h4 (x : A) : 4*x = (x+x)+(x+x) := by noncomm_ring
  rw [two_mul,h4,← sum_erase_eq_sub (mem_univ k)]
  simp only [map_add,map_sum,price]
  ring

theorem common_partition [∀ a : A, Finite (spectrum ℝ a)]
    (T : J → Tests W A) (u : B → K → W) (hu : ∀ b, Function.Injective (u b)) :
    ∃ (σ : Perm W) (E : B → J → K → A),
      (∀ b j k, 0 ≤ E b j k) ∧ (∀ b j, ∑ k, E b j k = 1) ∧
      (∑ b, ∑ j, ∑ k, (T j).state (σ (u b k)) (1-E b j k)) ≤
        (Fintype.card B:ℝ) * ∑ j, (Fintype.card K:ℝ) * fee (T j) (Fintype.card K) := by
  let cost := fun σ : Perm W => ∑ b, ∑ j, ∑ k, price (T j) (σ ∘ u b) k
  obtain ⟨σ,hσ⟩ := avg_choice cost
  choose E hp hn he using (fun b j => decision_bound (T j) (σ ∘ u b))
  refine ⟨σ,E,hp,hn,?_⟩
  refine (sum_le_sum (fun b _ => sum_le_sum (fun j _ => sum_le_sum
    (fun k _ => he b j k)))).trans (hσ.trans ?_)
  unfold cost
  simp_rw [← sum_avg]
  refine (sum_le_sum (fun b _ => sum_le_sum (fun j _ => sum_le_sum
    (fun k _ => price_avg (T j) (u b) (hu b) k)))).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]

end
end S7
