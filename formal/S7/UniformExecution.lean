module

public import S7.ReliableInterval

/-! The uniform integer-output estimate and the broadcast bound with the
same physical protocol and the same placement of its populated groups. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

theorem uniform_length_protocol {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b n : ℕ, 2 ≤ b → 2 ≤ n →
      let r := (b:ℝ)+1
      ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
        (σ : α → Perm (Fin (b+1))) (w : α → ℝ), Fintype.card α ≤ (b+1)^3+1 ∧
        (∀ a, 0 < w a) ∧ (∑ a, w a = 1) ∧ BalancedOrders σ w ∧
        Fintype.card (Positions n w) ≤ n ∧
        ∃ k m : ℕ, k ≤ (b+1)^2 * sweepCount n r ∧
          n*rate r*(1-C*(r^3*log n/n)^((2:ℝ)/5)) ≤ (m:ℝ) ∧
          Fitted (Positions n w) (inputW (b+1) n) b k m ((n:ℝ)^(-c)) ∧
          GHZProtocol (inputW (b+1) n) k m ((n:ℝ)^(-c)) := by
  obtain ⟨C,hC,h⟩ := uniform_output hc
  refine ⟨C,hC,fun b n hb hn => ?_⟩
  obtain ⟨α,_,_,σ,w,hα,hw,hw',ho,hpos,k,m,hk,hm,he⟩ := h b n hb hn
  exact ⟨α,_,_,σ,w,hα,hw,hw',ho,hpos,k,m,hk,hm,he,fitted_protocol he⟩

end
end S7
