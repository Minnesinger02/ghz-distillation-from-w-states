module

public import S7.Binary

/-! A matching lower and upper bound for the explicit joint-program
relaxation. Coordinate steps enter through the same joint rule. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {ι : Type} [DecidableEq ι] {P : Finset ι} {a b : ι → ℝ} {g : ℝ}

theorem decrease_flow (h : Decrease P a b g) :
    Flow P (evalAt a) (evalAt b) (g*log 2) := by
  obtain ⟨i,hi,c,hc,he,ht,hj⟩ := weak_trial h
  let p : Program P (fun _ : Unit => 1) (fun _ => a) (fun _ => evalAt c)
      (fun _ j => if j = i then partyS P a i - partyS P c i else 0) := {
    H := log 2
    h := fun j => if j = i then log 2 else 0
    R := fun j => if j = i then log 2 - g*log 2 else 0
    s := fun _ j => if j = i then partyS P c j else partyS P a j
    c := fun _ _ => 0
    nn := fun _ => zero_le_one
    run := fun _ => ht
    chain := by simp [hi]
    dpi := by
      intro _ j _
      by_cases hji : j = i <;> simp [hji]
    feasible := by
      intro j hj'
      by_cases hji : j = i
      · simp [hji,mix,evalAt,ent]
      have hh := hj j (mem_erase.mpr ⟨hji,hj'⟩)
      simp [hji,Ne.symm hji,mix,evalAt,ent,hi]
      linarith
  }
  have h1 : Flow P (evalAt a) (evalAt c) (g*log 2) := by
    have e (v : ι → ℝ) : mix (fun _ : Unit => 1) (fun _ => evalAt v) = evalAt v := by
      funext f; simp [mix]
    have eq : p.H - (∑ j ∈ P, p.R j) = g*log 2 := by simp [p,hi]
    have H := Flow.joint p
    rwa [eq,e,e] at H
  have hb : Valid P b := by
    constructor
    · intro j hj'; rw [← he j hj']; exact hc.nn j hj'
    rw [← sum_congr (s₁:=P) rfl he]; exact hc.norm
  have hs : SamePairs P c b := fun j hj' k hk _ => by rw [he j hj',he k hk]
  have h2 := Flow.announce (Trial.basis hc hb hs (Trial.leaf hb))
  simpa using Flow.next h1 h2

theorem schedule_flow (h : Schedule P a b g) :
    Flow P (evalAt a) 0 (g*log 2) := by
  induction h with
  | stop hv => rw [zero_mul]; exact .discard hv
  | step h _ ih => rw [add_mul]; exact .next (decrease_flow h) ih

def programRates (b : ℕ) : Set ℝ :=
  {g | Flow (range (b+1)) (evalAt (fun _ => 1/((b:ℝ)+1))) 0 (g*log 2)}

theorem recursion_optimal {b : ℕ} (hb : 2 ≤ b) :
    IsLUB (programRates b) (rate ((b:ℝ)+1)) := by
  constructor
  · intro g hg
    have hu := flow_W (P:=range (b+1)) (g:=g) (by rw [card_range]; omega)
    simp only [card_range,Nat.cast_add,Nat.cast_one] at hu
    exact hu hg
  intro R hR
  apply (grid_optimal hb).2.2
  rintro g ⟨c,h⟩
  exact hR (show g ∈ programRates b from schedule_flow h)

/-- The same value holds on any intermediate class of rates. To apply
this to a physical recursion one supplies the grid realizations and the embedding. -/
theorem intermediate_optimal {b : ℕ} (hb : 2 ≤ b) (S : Set ℝ)
    (lower : ∀ q m, 2 ≤ q → q ≤ m → ∃ g ∈ S, credit hb q m ≤ g)
    (upper : S ⊆ programRates b) : IsLUB S (rate ((b:ℝ)+1)) := by
  refine ⟨fun _ hg => (recursion_optimal hb).1 (upper hg),?_⟩
  intro R hR
  apply (grid_optimal hb).1.2
  rintro _ ⟨q,m,hq,hm,rfl⟩
  obtain ⟨g,hg,h⟩ := lower q m hq hm
  exact h.trans (hR hg)

end
end S7
