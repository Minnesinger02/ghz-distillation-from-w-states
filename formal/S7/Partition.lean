module

public import S7.Keep

/-! Local regrouping by a partition of the input positions. The same
wire permutation is used at each site. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {ν U V ι : Type} [Fintype ν] [DecidableEq ν] [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

abbrev Config (ι ν : Type) := ι → ν → Bit

def joinWords (ι : Type) (e : (U ⊕ V) ≃ ν) : (Config ι V × Config ι U) ≃ Config ι ν where
  toFun z i t := Sum.elim (z.2 i) (z.1 i) (e.symm t)
  invFun z := (fun i t => z i (e (.inr t)),fun i t => z i (e (.inl t)))
  left_inv z := by simp
  right_inv z := by
    funext i t
    obtain ⟨u,rfl⟩ := e.surjective t
    cases u <;> simp

def splitData (ι : Type) [Fintype ι] [DecidableEq ι] (e : (U ⊕ V) ≃ ν) :
    DataSpace ι ν →ₗᵢ[ℂ] BlocksOf (Config ι V) (DataSpace ι U) where
  toFun x := WithLp.toLp 2 fun v => WithLp.toLp 2 fun u => x (joinWords ι e (v,u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have he := (joinWords ι e).sum_comp (fun z => ‖x z‖^2)
    rw [Fintype.sum_prod_type] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [PiLp.norm_sq_eq_of_L2]
    exact he

def mergeData (ι : Type) [Fintype ι] [DecidableEq ι] (e : (U ⊕ V) ≃ ν) :
    BlocksOf (Config ι V) (DataSpace ι U) →ₗᵢ[ℂ] DataSpace ι ν where
  toFun x := WithLp.toLp 2 fun z =>
    x ((joinWords ι e).symm z).1 ((joinWords ι e).symm z).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have he := (joinWords ι e).symm.sum_comp (fun z => ‖x z.1 z.2‖^2)
    rw [Fintype.sum_prod_type] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [PiLp.norm_sq_eq_of_L2]
    exact he

theorem merge_split (e : (U ⊕ V) ≃ ν) (x : DataSpace ι ν) :
    mergeData ι e (splitData ι e x) = x := by
  ext z
  change x (joinWords ι e ((joinWords ι e).symm z)) = _
  rw [Equiv.apply_symm_apply]

variable {H B : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype B]

def withRest (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Register B) (hv : ‖v‖ = 1) : H →ₗᵢ[ℂ] BlocksOf B H where
  toFun x := WithLp.toLp 2 fun z => v z • x
  map_add' _ _ := by ext; simp
  map_smul' c x := by ext; simp [smul_comm c]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
    change (∑ z, ‖v z • x‖^2) = _
    simp only [norm_smul,mul_pow,← sum_mul,← PiLp.norm_sq_eq_of_L2,hv,one_pow,one_mul]

def leftData (e : (U ⊕ V) ≃ ν) (a : ν → ι → ℝ) := fun u => a (e (.inl u))
def rightData (e : (U ⊕ V) ≃ ν) (a : ν → ι → ℝ) := fun v => a (e (.inr v))

theorem split_state (e : (U ⊕ V) ≃ ν) (a : ν → ι → ℝ) (h : ‖blockState (rightData e a)‖ = 1) :
    splitData ι e (blockState a) =
      withRest (DataSpace ι U) (blockState (rightData e a)) h (blockState (leftData e a)) := by
  ext v u
  change (∏ t, psi (a t) (fun i => joinWords ι e (v,u) i t)) =
    (∏ t, psi (rightData e a t) (fun i => v i t)) *
      (∏ t, psi (leftData e a t) (fun i => u i t))
  rw [← e.prod_comp (fun t => psi (a t) (fun i => joinWords ι e (v,u) i t)),
    Fintype.prod_sum_type,mul_comm]
  simp [leftData,rightData,joinWords]

end
end S7
