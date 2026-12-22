module

public import S7.PoolComposition

/-! Every finite conditional history tree is a weighted-class recursion.
No branch, including the unselected part of its input, is counted twice. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

theorem history_pool {r : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {φ : I → PhysFactor r} {g : ℝ} (h : HistoryTree r φ g) :
    PoolRun r (stock φ) 0 g := by
  induction h with
  | terminate φ => exact .discard φ
  | discard S φ _ ih => exact stock_discard φ S ih
  | relabel e φ _ ih =>
    have he : stock (fun j => φ (e j)) = stock φ := by
      funext t
      exact e.sum_comp (fun i => t (φ i))
    rwa [he] at ih
  | localIso φ U _ ih => simpa only [zero_add] using (PoolRun.localIso φ U).next ih
  | timeShare w hw hsum φ g _ ih =>
    have hh := pool_branches (fun _ => stock φ) w g hw (fun j _ => ih j)
    rw [← sum_smul,hsum,one_smul] at hh
    exact hh
  | announceStage e φ M g _ ih =>
    simpa only [jointCredit,ite_eq_right (show ¬(false = true) by decide),zero_add] using
      pool_continuation φ e M false g ih
  | codedStage e φ M g _ ih =>
    exact pool_continuation φ e M true g ih

end
end S7
