module

public import S7.MixedUnitary

/-! The sender measures only the bin. Receiver instruments are isometries
for every individual public message, including each unbinned word. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {D W B K T : Type} [Fintype D] [Fintype W] [Fintype K] [Fintype B] [Fintype T]
    {r : ℕ} (P : Channel W (Register D) (Register D)) (U : W → Gate D)
    (V : Fin r → W → Gate D) (e : B × K ⊕ T ≃ W)

def afterUnit (F : Gate D) (A : Register D →L[ℂ] Register D) : Wire D D :=
  F.toLinearEquiv.toLinearMap.comp A.toLinearMap

theorem afterUnit_norm (F : Gate D) (A : Register D →L[ℂ] Register D) (x : Register D) :
    ‖afterUnit F A x‖ = ‖A x‖ := F.norm_map (A x)

variable [DecidableEq K] (k : K)
    (L : B → Fin r → K → Register D →L[ℂ] Register D)

def announced : B ⊕ T → K → Wire D D :=
  Sum.elim (fun b l => afterUnit (U (e (.inl (b,l)))) (P.K (e (.inl (b,l)))))
    (fun t => atLabel k (P.K (e (.inr t))).toLinearMap)

def decoded : B ⊕ T → Fin r → K → Wire D D :=
  Sum.elim (fun b j l => afterUnit (V j (e (.inl (b,l)))) (CFC.sqrt (L b j l)))
    (fun _ _ => atLabel k LinearMap.id)

theorem announced_complete :
    InstrumentNorm (fun z => packLabel (announced P U e k z)) := by
  intro x
  rw [← channel_norm P x,← e.sum_comp (fun w => ‖P.K w x‖^2),
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    simp only [announced,Sum.elim_inl,pack_norm,afterUnit_norm]
  exact sum_congr rfl fun t _ => at_label_norm k _ _

omit [Fintype W] [Fintype B] [Fintype T] in
theorem decoded_isometry (hp : ∀ b j l, 0 ≤ L b j l) (hn : ∀ b j, ∑ l, L b j l = 1)
    (z : B ⊕ T) (j : Fin r) (x : Register D) :
    ‖packLabel (decoded V e k L z j) x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  cases z with
  | inl b =>
    have hs (l : K) : ‖CFC.sqrt (L b j l) x‖^2 = vectorState x (L b j l) := by
      rw [← vector_norm,(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
        CFC.sqrt_mul_sqrt_self _ (hp b j l)]
    simp only [decoded,Sum.elim_inl,pack_norm,afterUnit_norm,hs,← map_sum,hn,vector_one]
  | inr t => exact at_label_norm k LinearMap.id x

end
end S7
