module

public import S7.Tree
public import S7.RateProgram
public import S7.Optimal

/-! Section 6 as a real-valued relaxation. A joint program retains the
complement constraints, classical chain rule and per-party data processing.
These are explicit restrictions on its variables. No upper bound on the
reward or on the change of potential is a rule of this system. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]

/-- H and h are the joint and marginal outcome entropies. c is the
classical information with the earlier outcomes. s is local output entropy
conditioned only on the local outcome. All entries are in nats. -/
structure Program (P : Finset ι) (w : κ → ℝ) (a : κ → ι → ℝ)
    (X : κ → Collection ι) (D : κ → ι → ℝ) where
  H : ℝ
  h : ι → ℝ
  R : ι → ℝ
  c : κ → ι → ℝ
  s : κ → ι → ℝ
  nn : ∀ k, 0 ≤ w k
  run : ∀ k, Trial P (a k) (X k) (D k)
  chain : (∑ i ∈ P, h i) - H = ∑ k, w k * ∑ i ∈ P, c k i
  dpi : ∀ k, ∀ i ∈ P, c k i + s k i ≤ partyS P (a k) i - D k i
  feasible : ∀ j ∈ P, H - h j + mix w X (ent P j) - (∑ k, w k*s k j)
      ≤ ∑ i ∈ P.erase j, R i

variable {P : Finset ι} {w : κ → ℝ} {a D : κ → ι → ℝ} {X : κ → Collection ι}

theorem program_step (hr : 2 ≤ P.card) (p : Program P w a X D) :
    p.H - (∑ i ∈ P, p.R i) + mix w X (potential P) ≤
      mix w (fun k => evalAt (a k)) (potential P) := by
  let C := fun k => w k * ((∑ i ∈ P, p.c k i) +
      ∑ i ∈ P, (p.s k i-X k (ent P i)))
  refine joint_program_bound P univ hr p.H p.R p.h (fun i => ∑ k, w k*p.s k i)
    (fun i => mix w X (ent P i)) C (fun k => w k*potential P (a k))
    (fun k => w k*X k (potential P)) p.feasible ?_ ?_
  · rw [p.chain]
    unfold C mix
    simp_rw [← sum_sub_distrib,← mul_sub]
    rw [sum_comm (s:=P)]
    simp_rw [← mul_sum,mul_add,sum_add_distrib]
  intro k _
  have he : (∑ i ∈ P, p.c k i) + (∑ i ∈ P, (p.s k i - X k (ent P i))) ≤
      recLoss P (a k) (X k) (D k) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => by linarith [p.dpi k i hi]
  refine (mul_le_mul_of_nonneg_left (he.trans (trial_bound hr (p.run k)).2) (p.nn k)).trans_eq ?_
  ring

/-- Finite recursion in nats. Extensional equality of collections allows
regrouping. Zero-credit announcements, discards and time sharing are
separate rules. The final collection is also explicit. -/
inductive Flow (P : Finset ι) : Collection ι → Collection ι → ℝ → Prop where
  | skip (A : Collection ι) : Flow P A A 0
  | discard {a : ι → ℝ} : Valid P a → Flow P (evalAt a) 0 0
  | announce {a D : ι → ℝ} {X : Collection ι} : Trial P a X D → Flow P (evalAt a) X 0
  | joint {κ : Type} [Fintype κ] {w : κ → ℝ} {a D : κ → ι → ℝ} {X : κ → Collection ι}
      (p : Program P w a X D) :
      Flow P (mix w (fun k => evalAt (a k))) (mix w X) (p.H-∑ i ∈ P, p.R i)
  | weight {A B : Collection ι} {g t : ℝ} : 0 ≤ t → Flow P A B g →
      Flow P (fun f => t*A f) (fun f => t*B f) (t*g)
  | group {A B C D : Collection ι} {g h : ℝ} : Flow P A B g → Flow P C D h →
      Flow P (A+C) (B+D) (g+h)
  | next {A B C : Collection ι} {g h : ℝ} : Flow P A B g → Flow P B C h →
      Flow P A C (g+h)

theorem flow_bound {A B : Collection ι} {g : ℝ} (hr : 2 ≤ P.card) (h : Flow P A B g) :
    g + B (potential P) ≤ A (potential P) := by
  induction h with
  | skip => simp
  | discard h => simpa [evalAt] using potential_nonneg hr h.nn h.norm
  | announce h => rw [zero_add]; exact (trial_bound hr h).1
  | joint p => exact program_step hr p
  | weight ht _ ih => rw [← mul_add]; exact mul_le_mul_of_nonneg_left ih ht
  | group _ _ ih ih' => simp only [Pi.add_apply]; linarith
  | next _ _ ih ih' => linarith

theorem flow_W (hr : 2 ≤ P.card) {g : ℝ}
    (h : Flow P (evalAt (fun _ => 1/(P.card:ℝ))) 0 (g * log 2)) : g ≤ rate P.card := by
  have H := flow_bound hr h
  simp only [Pi.zero_apply,add_zero,evalAt,potential_W hr] at H
  exact le_of_mul_le_mul_right H log_two_pos

end
end S7
