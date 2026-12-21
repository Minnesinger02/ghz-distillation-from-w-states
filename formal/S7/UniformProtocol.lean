module

public import S7.Allocation
public import S7.Achievability

/-! Theorem 6. The input positions are the actual rounded copies.
Unused inputs can be ignored. Every output includes all GHZ digits
and the residual state in one half trace norm bound. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section

def UniformProtocol (b n : ℕ) (c C : ℝ) :=
  let r := (b:ℝ)+1
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
    (σ : α → Perm (Fin (b+1))) (w : α → ℝ), Fintype.card α ≤ (b+1)^3+1 ∧
    (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ BalancedOrders σ w ∧
    Fintype.card (Positions n w) ≤ n ∧
    ∃ (k m : ℕ) (d : ℝ), k ≤ (b+1)^2 * sweepCount n r ∧
      n*rate r*(1-C*(r^3*log n/n)^((2:ℝ)/5)) ≤ (m:ℝ) ∧
      DeliversTrace (fun _ : Positions n w => initial (b+1)) (fun _ _ => d)
        b k m ((n:ℝ)^(-c))

theorem uniform_protocol {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    UniformProtocol b n c (4096*(1024*(2*c+10))) := by
  classical
  let r := (b:ℝ)+1
  let T := sweepCount n r
  let p := 2*c+10
  have hp : 1 ≤ p := by unfold p; linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨α,hα,σ,w,hs,hw,hw',ho⟩ := sweep_orders hb
  refine ⟨α,hα,inferInstance,σ,w,hs,hw,hw',ho,allocation n hw hw',?_⟩
  have hu := length_from_groups hb hn (show 1 ≤ 1024*p by linarith) hs ho
  let a := fun _ : Positions n w => initial (b+1)
  have ha : ∀ t, Valid univ (a t) := fun t => initial_valid (by omega)
  by_cases hQ : 32 ≤ (n:ℝ)/(r^3*log n)
  · obtain ⟨m,hd,hl⟩ := rounded_codes hb hn hp hw ho T
    obtain ⟨hm,ht⟩ := hu m (fun _ => hl)
    obtain ⟨ht,hk⟩ := ht hQ
    have ht' : 0 < T := lt_of_lt_of_le (by decide : 0 < 2) ht
    have hk' : (((T*(b+1)^2:ℕ)):ℝ) ≤ n := by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_comm]
      exact hk
    have hb' : (b:ℝ) ≤ n := by
      have h₁ : (1:ℝ) ≤ T := by exact_mod_cast ht'
      have h₂ : (b:ℝ) ≤ ((b:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) b]
      exact h₂.trans ((le_mul_of_one_le_right (sq_nonneg _) h₁).trans hk)
    have he := (mul_le_mul_of_nonneg_right hk' (show 0 ≤ groupError p n b from
      sqrt_nonneg _)).trans (compose_polynomial (c:=c) hn' hb')
    have hi : uniformCopies (Positions n w) b T T = a := by
      funext t j
      simp [uniformCopies,a,initial,quadLevel,ht'.ne']
    have hf : uniformCopies (Positions n w) b T 0 = (fun _ _ => 0) := by
      funext t j; simp [uniformCopies,quadLevel]
    rw [hi,hf] at hd
    refine ⟨T*(b+1)^2,∑ l ∈ range T, ∑ k, ∑ i, m l k i,0,(Nat.mul_comm _ _).le,?_,
      segment_trace hd ha (fun _ => ⟨fun _ _ => le_rfl,by simp⟩) he⟩
    simp only [Nat.cast_sum]
    exact hm
  have h0 := (hu (fun _ _ _ => 0) (fun h => (hQ h).elim)).1
  refine ⟨0,0,1/((b+1:ℕ):ℝ),Nat.zero_le _,?_,?_⟩
  · simpa only [Nat.cast_zero,sum_const_zero] using h0
  exact segment_trace (empty_segment a b) ha ha (by positivity)

theorem uniform_distillation {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → UniformProtocol b n c C :=
  ⟨_,by positivity,fun _ _ hb hn => uniform_protocol hb hn hc⟩

end
end S7
