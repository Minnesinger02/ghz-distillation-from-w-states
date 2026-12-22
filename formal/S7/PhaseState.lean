module

public import S7.Triangular

/-! Carry a complex vacuum along a sequence of fixed instruments. The
phase in the auxiliary triangular array is used only for the loss bound.
The physical operator is the same at every input to the measurement. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

structure PhaseState (ι : Type) [Fintype ι] where
  a : ι → ℝ
  z : ℂ
  valid : Valid univ a
  norm : ‖z‖^2 = 1-∑ j, a j

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

def startState {a : ι → ℝ} (h : Valid univ a) : PhaseState ι where
  a := a
  z := ↑(vac univ a)
  valid := h
  norm := by
    rw [vac,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (sub_nonneg.mpr h.norm)]

def phaseKet (s : PhaseState ι) := wKet s.z s.a

theorem phase_unit (s : PhaseState ι) : ‖phaseKet s‖ = 1 :=
  w_unit _ _ (fun j => s.valid.nn j (mem_univ _)) s.norm

def aligned (K : QR X) (s : PhaseState ι) : Tri X where
  A x := phasor s.z * K.A x
  B := K.B
  C := K.C
  col0 := by
    have hh : Complex.normSq (phasor s.z) = 1 := by
      rw [Complex.normSq_eq_norm_sq,phasor_unit,one_pow]
    simp only [Complex.normSq_mul,hh,one_mul,K.col0]
  col1 := K.col1
  orth := by rw [show (∑ x, phasor s.z * K.A x * starRingEnd ℂ (K.B x)) =
      phasor s.z * ∑ x, K.A x * starRingEnd ℂ (K.B x) by simp only [mul_assoc,mul_sum],
      K.orth,mul_zero]

variable (K : QR X) (i : ι) (s : PhaseState ι) (x : X)

def outProb := born (aligned K s) univ i s.a x
def nextWeights := child (aligned K s) univ i s.a x
def nextVac := vAmp (aligned K s) univ i s.a x

omit [DecidableEq ι] in
theorem aligned_vac : nextVac K i s x = K.A x*s.z + K.B x*↑(√(s.a i)) := by
  have hv : vac univ s.a = ‖s.z‖ := by rw [vac,← s.norm,sqrt_sq (norm_nonneg _)]
  have hp : phasor s.z ≠ 0 := norm_ne_zero_iff.mp (by simp [phasor_unit])
  rw [nextVac,vAmp,hv,← phasor_apply s.z]
  simp only [aligned]
  field_simp

theorem outProb_nn : 0 ≤ outProb K i s x := born_nn _ (mem_univ _) s.valid _
theorem outProb_total : ∑ x, outProb K i s x = 1 := born_total _ (mem_univ _) s.valid

theorem next_norm : ‖nextVac K i s x‖^2 ≤ outProb K i s x := by
  rw [← Complex.normSq_eq_norm_sq]
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (s.valid.nn i (mem_univ _)) (Complex.normSq_nonneg _))
    (mul_nonneg (sum_nonneg fun j _ => s.valid.nn j (mem_univ _)) (Complex.normSq_nonneg _)))

def advance : PhaseState ι where
  a := nextWeights K i s x
  z := if outProb K i s x = 0 then 1 else nextVac K i s x / ↑(√(outProb K i s x))
  valid := child_valid _ (mem_univ _) s.valid _
  norm := by
    have hm : ∑ j, nextWeights K i s x j =
        (outProb K i s x - ‖nextVac K i s x‖^2)/outProb K i s x := by
      rw [← Complex.normSq_eq_norm_sq]
      exact child_mass _ (mem_univ _) _ _
    rw [hm]
    split
    · next he => simp [he]
    next he =>
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),div_pow,
        sq_sqrt (outProb_nn _ _ _ _),sub_div,div_self he,sub_sub_cancel]

theorem vacuum_update :
    (↑(√(outProb K i s x)):ℂ)*(advance K i s x).z = nextVac K i s x := by
  by_cases h : outProb K i s x = 0
  · have he : nextVac K i s x = 0 := norm_eq_zero.mp (by
      nlinarith [next_norm K i s x,norm_nonneg (nextVac K i s x)])
    simp [h,he]
  have hp := sqrt_pos.mpr ((outProb_nn K i s x).lt_of_ne (Ne.symm h))
  simp only [advance,ite_eq_right h]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

end
end S7
