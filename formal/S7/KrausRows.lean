module

public import S7.PhysicalW

/-! Translate the action of physical product Kraus operators to the row
arrays, including their normalization on every computational basis column. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

abbrev Wire (X Y : Type) [Fintype X] [Fintype Y] := Register X →ₗ[ℂ] Register Y

variable {ι X Y Z : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Fintype Z] {n p d : ℕ}

def ProductAction (K : Register (ι → X) →L[ℂ] Register (ι → Y))
    (L : ι → Wire X Y) : Prop :=
  ∀ x, K (tensorKet x) = tensorKet (fun i => L i (x i))

theorem tensor_column [DecidableEq X] (s : ι → X) :
    tensorKet (fun i => EuclideanSpace.single (s i) (1:ℂ)) =
    EuclideanSpace.single s (1:ℂ) := by
  ext t
  change (∏ i, EuclideanSpace.single (s i) (1:ℂ) (t i)) = _
  by_cases ht : t = s
  · subst t; simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  rw [prod_eq_zero (mem_univ i) (by simp [hi])]
  simp [ht]

theorem product_column [DecidableEq X] {K : Register (ι → X) →L[ℂ] Register (ι → Y)}
    {L : ι → Wire X Y} (h : ProductAction K L) (s : ι → X) (o : ι → Y) :
    K (EuclideanSpace.single s 1) o = ∏ i, L i (EuclideanSpace.single (s i) 1) (o i) := by
  rw [← tensor_column,h]
  rfl

abbrev QWord (n : ℕ) := Fin n → Bit

def physicalRows (L : ι → Wire (QWord n) (Fin d)) : Rows ι n d :=
  fun i k s => L i (EuclideanSpace.single (boolWire n s) 1) k

def inputW (p n : ℕ) : DataSpace (Fin p) (Fin n) := blockState (copies n (initial p))

theorem physical_ket (hp : 0 < p)
    {K : DataSpace (Fin p) (Fin n) →L[ℂ] OutSpace (Fin p) d}
    {L : Fin p → Wire (QWord n) (Fin d)} (h : ProductAction K L) :
    K (inputW p n) = resultKet (physicalRows L) := by
  rw [inputW,initial_expansion hp,map_smul,map_sum]
  ext o
  change _ = rawW n (fun i => physicalRows L i (o i)) / (↑(√((Fintype.card (Fin p):ℝ)^n)) : ℂ)
  rw [PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,Fintype.card_fin,
    raw_locations,div_eq_inv_mul]
  exact congrArg _ (sum_congr rfl fun a _ => product_column h _ o)

theorem gram_norm {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (K : H →L[ℂ] G) (x : H) :
    vectorState x ((adjoint K).comp K) = ‖K x‖^2 := by
  change (⟪(adjoint K) (K x),x⟫_ℂ).re = _
  rw [adjoint_inner_left,inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

theorem tni_columns {K : Z → DataSpace ι (Fin n) →L[ℂ] OutSpace ι d}
    {L : Z → ι → Wire (QWord n) (Fin d)} (h : ∀ z, ProductAction (K z) (L z))
    (ht : ∑ z, (adjoint (K z)).comp (K z) ≤ 1) :
    basisTNI (fun z => physicalRows (L z)) := by
  intro s
  let v := EuclideanSpace.single (fun i => boolWire n (s i)) (1:ℂ)
  have he (z : Z) : ‖K z v‖^2 = ∏ i, ∑ k, ‖physicalRows (L z) i k (s i)‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.prod_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [show K z v o = _ from product_column (h z) (fun i => boolWire n (s i)) o,
      norm_prod,← Finset.prod_pow]
    rfl
  have hv : ‖v‖ = 1 := by simp [v]
  have hh := vector_mono v ht
  simpa only [map_sum,gram_norm,vector_one,hv,one_pow,he] using hh

end
end S7
