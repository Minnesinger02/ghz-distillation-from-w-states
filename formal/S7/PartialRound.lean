module

public import S7.Partition

/-! Apply a round to selected copies while preserving the other copies.
The surrounding wire permutations are isometries on arbitrary inputs. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ν U V ι : Type} [Fintype ν] [DecidableEq ν] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {r m : ℕ}

def returnData (ι : Type) [Fintype ι] [DecidableEq ι] (e : (U ⊕ V) ≃ ν) (r m : ℕ) :
    BlocksOf (Config ι V) (Labels r m (DataSpace ι U)) →ₗᵢ[ℂ] Labels r m (DataSpace ι ν) where
  toFun x := WithLp.toLp 2 fun k => WithLp.toLp 2 fun o =>
    mergeData ι e (WithLp.toLp 2 fun v => x v k o)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    let f := fun v k o => ‖x v k o‖^2
    have he : (∑ k, ∑ o, ∑ v, f v k o) = ∑ v, ∑ k, ∑ o, f v k o := by
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    simp only [PiLp.norm_sq_eq_of_L2]
    change (∑ k, ∑ o, ∑ z, ‖mergeData ι e (WithLp.toLp 2 fun v => x v k o) z‖^2) = _
    simp_rw [← PiLp.norm_sq_eq_of_L2 _ (mergeData ι e _),LinearIsometry.norm_map]
    simpa only [f,PiLp.norm_sq_eq_of_L2] using he

def someRound (e : (U ⊕ V) ≃ ν) (A : RoundMap ι U r m) :=
  serial (afterEmbedding (splitData ι e) (through (Config ι V) A))
    (asChannel (returnData ι e r m))

theorem return_ideal (e : (U ⊕ V) ≃ ν) (c : ν → ι → ℝ)
    (h : ‖blockState (rightData e c)‖ = 1) (r m : ℕ) :
    returnData ι e r m (withRest _ (blockState (rightData e c)) h
      (addLabels r m _ (blockState (leftData e c)))) = addLabels r m _ (blockState c) := by
  ext k o z
  let v := ((joinWords ι e).symm z).1
  let u := ((joinWords ι e).symm z).2
  have he : blockState c z = blockState (rightData e c) v * blockState (leftData e c) u := by
    have h1 := merge_split e (blockState c)
    rw [split_state e c h] at h1
    exact congrArg (fun x : DataSpace ι ν => x z) h1.symm
  change blockState (rightData e c) v * recoveredTarget (Fin (2^m)) r (blockState (leftData e c)) k o u =
    recoveredTarget (Fin (2^m)) r (blockState c) k o z
  simp only [recoveredTarget,flagged,idealBlock,PiLp.smul_apply,smul_eq_mul]
  split <;> simp [he,mul_left_comm]

theorem subset_round (e : (U ⊕ V) ≃ ν) {a c : ν → ι → ℝ}
    (hc : ∀ t, Valid univ (c t)) (he : rightData e a = rightData e c)
    (A : RoundMap ι U r m) {ε : ℝ}
    (h : Close (vectorState (blockState (leftData e a)) ∘ pull A)
      (vectorState (addLabels r m _ (blockState (leftData e c)))) ε) :
    Close (vectorState (blockState a) ∘ pull (someRound e A))
      (vectorState (addLabels r m _ (blockState c))) ε := by
  let v := blockState (rightData e c)
  have hv : ‖v‖ = 1 := block_unit _ (fun _ => hc _)
  let J := withRest (Labels r m (DataSpace ι U)) v hv
  have h1 := close_channel (asChannel J) h
  rw [asChannel_eval] at h1
  have h2 := close_channel (asChannel (returnData ι e r m)) h1
  rw [asChannel_eval,return_ideal] at h2
  have hs : splitData ι e (blockState a) = withRest _ v hv (blockState (leftData e a)) := by
    have h' : ‖blockState (rightData e a)‖ = 1 := by rw [he]; exact hv
    rw [split_state e a h']
    ext w : 1
    change blockState (rightData e a) w • _ = v w • _
    rw [he]
  have ht : vectorState (splitData ι e (blockState a)) ∘ pull (through (Config ι V) A) =
      (vectorState (blockState (leftData e a)) ∘ pull A) ∘ pull (asChannel J) := by
    rw [hs]
    funext T
    simp only [Function.comp_apply,pull_vector,Fintype.sum_unique]
    refine sum_congr rfl fun b _ => ?_
    have hu (y : DataSpace ι U) : (through (Config ι V) A).K b (withRest _ v hv y) =
        J (A.K b y) := by
      ext w : 1
      exact map_smul (A.K b) (v w) y
    rw [hu]
    rfl
  rw [someRound,serial_eval,embed_eval,ht]
  exact h2

end
end S7
