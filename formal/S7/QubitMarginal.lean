module

public import S7.WVector

/-! The complete complex marginal of a single-excitation state. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
noncomputable section

def QForm (A : Qubit →L[ℂ] Qubit) (z : ℂ) (a : ℝ) :=
  ∀ x : Qubit, A x 0 = (1-a)*x 0 + z*↑(√a)*x 1 ∧
    A x 1 = conj z*↑(√a)*x 0 + (a:ℂ)*x 1

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem sliced_entry (i : ι) (x : Qubits ι) (b c : Bit) :
    reduceTo i x (EuclideanSpace.single c 1) b =
      ∑ z, conj (slice i x z c) * slice i x z b := by
  simp [reduceTo,sum_apply,rankOne_apply,EuclideanSpace.inner_single_right]

theorem slice_mass (i : ι) (x : Qubits ι) :
    reduceTo i x (EuclideanSpace.single 0 1) 0 +
      reduceTo i x (EuclideanSpace.single 1 1) 1 = (↑(‖x‖^2) : ℂ) := by
  rw [sliced_entry,sliced_entry,← sum_add_distrib]
  have he := slice_inner i x x
  rw [inner_self_eq_norm_sq_to_K] at he
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun z _ => ?_
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp only [RCLike.inner_apply,mul_comm]

theorem slice_vac (i : ι) (z : ℂ) (a : ι → ℝ) :
    slice i (wKet z a) 0 0 = z := by
  have h : (Equiv.funSplitAt i Bit).symm (0,0) = 0 := by
    apply (Equiv.funSplitAt i Bit).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change wKet z a ((Equiv.funSplitAt i Bit).symm (0,0)) = _
  rw [h,w_vac]

theorem slice_exc (i : ι) (z : ℂ) (a : ι → ℝ) (s : Rest i Bit) :
    slice i (wKet z a) s 1 = if s = 0 then (↑(√(a i)) : ℂ) else 0 := by
  let e := Equiv.funSplitAt i Bit
  have he : e (excited i) = (1,0) := by
    refine Prod.ext (by simp [e,excited,Equiv.funSplitAt,Equiv.piSplitAt]) ?_
    funext j
    change excited i j.val = 0
    simp [excited,j.property]
  change wKet z a (e.symm (1,s)) = _
  rw [w_site z a i _ (congrArg Prod.fst (e.apply_symm_apply (1,s)))]
  simp [Equiv.symm_apply_eq,he]

theorem w_marginal (i : ι) (z : ℂ) (a : ι → ℝ) (hi : 0 ≤ a i) (hx : ‖wKet z a‖ = 1) :
    QForm (reduceTo i (wKet z a)) z (a i) := by
  let A := reduceTo i (wKet z a)
  let e (b : Bit) : Qubit := EuclideanSpace.single b 1
  have h11 : A (e 1) 1 = (a i:ℂ) := by
    unfold A e
    rw [sliced_entry]
    simp [slice_exc,mul_ite,← sq,← Complex.ofReal_pow,sq_sqrt hi]
  have h00 : A (e 0) 0 = 1-(a i:ℂ) := by
    have hm := slice_mass i (wKet z a)
    rw [hx,one_pow,Complex.ofReal_one] at hm
    exact eq_sub_of_add_eq ((congrArg (A (e 0) 0 + ·) h11.symm).trans hm)
  have h01 : A (e 1) 0 = z*↑(√(a i)) := by
    unfold A e
    rw [sliced_entry]
    simp only [slice_exc,apply_ite,map_zero,Complex.conj_ofReal,zero_mul,sum_ite_eq',
      mem_univ,ite_true,slice_vac,mul_comm]
  have h10 : A (e 0) 1 = conj z*↑(√(a i)) := by
    unfold A e
    rw [sliced_entry]
    simp [slice_exc,mul_ite,slice_vac]
  intro x
  change A x 0 = _ ∧ A x 1 = _
  unfold e at h00 h11 h01 h10
  rw [array_component A x 0,array_component A x 1,Fin.sum_univ_two,Fin.sum_univ_two,h00,h01,h10,h11]
  constructor <;> ring

end
end S7
