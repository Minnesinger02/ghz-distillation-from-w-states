module

public import S7.Orbit

/-! Exact supremum on an equally supplied orbit. The normalization is
per original factor, in nats. Repeated vectors keep their multiplicity. -/
@[expose] public section
namespace S7
open Finset Equiv
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ}

theorem flow_sum {κ : Type} (S : Finset κ) (X Y : κ → Collection ι) (g : κ → ℝ)
    (h : ∀ k, Flow univ (X k) (Y k) (g k)) :
    Flow univ (∑ k ∈ S, X k) (∑ k ∈ S, Y k) (∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .skip _
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact .group (h i) ih

theorem orbit_flow {g : ℝ} (hr : 2 ≤ Fintype.card ι) (h : Pooled a b g) :
    Flow univ (orbit a) 0 ((Fintype.card (Perm ι):ℝ)*g/((Fintype.card ι:ℝ)-1)) := by
  induction h with
  | @stop a h =>
    have H := flow_sum univ (fun σ => evalAt (permute a σ)) (fun _ => 0) (fun _ => 0)
      (fun σ => Flow.discard (perm_valid h σ))
    have he : (∑ σ, evalAt (permute a σ)) = orbit a := by
      funext f; rw [Finset.sum_apply]; rfl
    simpa only [he,sum_const_zero,mul_zero,zero_div] using H
  | @move a b d g i h hp hn hl he _ ih =>
    have H := flow_sum univ (fun s => pack i s a) (fun s => pack i s b)
      (fun s => (∑ σ, inGroup i s σ)*pay i a b/((Fintype.card ι:ℝ)-1))
      (fun s => group_step i s hr h hp hn hl he)
    have ht : (∑ s, ∑ σ, inGroup i s σ) = (Fintype.card (Perm ι):ℝ) := by
      rw [sum_comm]
      simp [inGroup]
    rw [orbit_split,orbit_split,← sum_div,← sum_mul,ht] at H
    rw [mul_add,add_div]
    exact H.next ih

def orbitRates (a : ι → ℝ) : Set ℝ :=
  {g | Flow univ (orbit a) 0 ((Fintype.card (Perm ι):ℝ)*g)}

theorem orbit_optimal (h : Valid univ a) (hr : 2 ≤ Fintype.card ι) :
    IsLUB (orbitRates a) (potential univ a) := by
  have hp : 0 < (Fintype.card (Perm ι):ℝ) := by exact_mod_cast Fintype.card_pos
  have hr' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have hb : 0 < (Fintype.card ι:ℝ)-1 := by linarith
  constructor
  · intro g hg
    have H := flow_bound (P:=univ) (by simpa using hr)
      (show Flow univ (orbit a) 0 ((Fintype.card (Perm ι):ℝ)*g) from hg)
    simp only [orbit,Pi.zero_apply,add_zero,perm_potential,sum_const,card_univ,nsmul_eq_mul] at H
    exact le_of_mul_le_mul_left H hp
  intro R hR
  apply le_of_mul_le_mul_left _ hb
  apply (pooled_optimal h hr).2
  rintro g ⟨b,hg⟩
  have hv : g / ((Fintype.card ι:ℝ)-1) ∈ orbitRates a := by
    apply show Flow univ (orbit a) 0 ((Fintype.card (Perm ι):ℝ) * (g/((Fintype.card ι:ℝ)-1))) →
      g / ((Fintype.card ι:ℝ)-1) ∈ orbitRates a from id
    rw [← mul_div_assoc]
    exact orbit_flow hr hg
  rw [mul_comm _ R]
  exact (div_le_iff₀ hb).mp (hR hv)

end
end S7
