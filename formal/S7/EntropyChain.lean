module

public import S7.ReceiverInfo

/-! The classical chain identity follows from the recorded measurements.
The time index is the actual order of the parties within a factor. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

theorem record_chain {a d c s u b t : ℝ} (h : ReceiverInfo a d c s u b t) :
    u - c = t - b := by
  cases h with
  | fromChannel D p hp hn P Q hm hP w hw q hq V U hv hu nv nu =>
    have hq1 (y) : ∑ x, q y x = 1 := by
      have ho := congrFun (recorded_output (hq y) (hu y)) 1
      rw [Function.comp_apply,pull_one,hP,obs_one,Fintype.sum_sigma] at ho
      simp only [obs_one] at nu
      simpa only [cq,← mul_sum,nu,mul_one] using ho
    simp only [shannon,Fintype.sum_prod_type,negMulLog_mul,sum_add_distrib,← sum_mul,hq1,
      one_mul,← mul_sum]
    ring

variable {κ : Type} [Fintype κ] {r : ℕ}

theorem records_program {w : κ → ℝ} {a D : κ → Fin r → ℝ}
    {X : κ → Collection (Fin r)} (R : Fin r → ℝ) (c s u : κ → Fin r → ℝ) (b : κ → ℕ → ℝ)
    (hn : ∀ k, 0 ≤ w k) (hrun : ∀ k, Trial univ (a k) (X k) (D k))
    (zero : ∀ k, b k 0 = 0)
    (data : ∀ k i, ReceiverInfo (partyS univ (a k) i) (D k i) (c k i) (s k i)
      (u k i) (b k i.val) (b k (i.val+1)))
    (feas : ∀ j, (∑ k, w k*b k r) - (∑ k, w k*u k j) + mix w X (ent univ j) -
      (∑ k, w k*s k j) ≤ ∑ i ∈ univ.erase j, R i) :
    Flow univ (mix w (fun k => evalAt (a k))) (mix w X) ((∑ k, w k*b k r)-∑ i, R i) := by
  refine measured_program _ R (fun i => ∑ k, w k*u k i) c s hn hrun ?_
    (fun k i _ => ⟨_,_,_,data k i⟩) (fun j _ => feas j)
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have ht : (∑ i, (u k i - c k i)) = b k r := by
    simp_rw [fun i => record_chain (data k i)]
    rw [Fin.sum_univ_eq_sum_range (fun i => b k (i+1) - b k i),sum_range_sub,zero,sub_zero]
  rw [← mul_sum,← mul_sub,← ht,sum_sub_distrib,sub_sub_cancel]

end
end S7
