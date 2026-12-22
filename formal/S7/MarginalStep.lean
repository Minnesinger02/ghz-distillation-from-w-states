module

public import S7.BranchAction
public import S7.EntropyChain

/-! Local consistency and no signalling, proved from the actual ket
update. These give the hypotheses for the recorded-channel theorem. -/
@[expose] public section
namespace S7
open Finset Real ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

theorem site_adjoint (i : ι) (A : Qubit →L[ℂ] Qubit) :
    adjoint (atSite i A) = atSite i (adjoint A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,slice_inner i x,slice_inner i _ y]
  exact sum_congr rfl fun z _ => by rw [slice_at,slice_at,adjoint_inner_left]

def marginal (s : PhaseState ι) (i : ι) :=
  spectralData (reduceTo i (phaseKet s)) (reduce_pos _ _)

theorem marginal_obs (s : PhaseState ι) (i : ι) (T : Qubit →L[ℂ] Qubit) :
    obs (marginal s i) T = vectorState (phaseKet s) (atSite i T) := by
  rw [marginal,spectral_obs,reduce_trace]

theorem marginal_one (s : PhaseState ι) (i : ι) : obs (marginal s i) 1 = 1 := by
  rw [marginal_obs]
  change vectorState (phaseKet s) (siteHom i 1) = _
  rw [map_one,vector_one,phase_unit,one_pow]

theorem marginal_S (s : PhaseState ι) (i : ι) :
    vEntropy (marginal s i) = partyS univ s.a i :=
  w_entropy i s.a (fun j => s.valid.nn _ (mem_univ j)) s.norm

variable (K : QR X) (i : ι) (s : PhaseState ι)

theorem scaled_obs (x : X) (T : Qubits ι →L[ℂ] Qubits ι) :
    outProb K i s x * vectorState (phaseKet (advance K i s x)) T =
      vectorState (phaseKet s) (adjoint (atSite i (triangular K.toTri x)) * T *
        atSite i (triangular K.toTri x)) := by
  let A := atSite i (triangular K.toTri x)
  have he : vectorState (phaseKet s) (adjoint A*T*A) =
      vectorState (A (phaseKet s)) T := by
    change (⟪adjoint A (T (A (phaseKet s))),phaseKet s⟫_ℂ).re = _
    rw [adjoint_inner_left]
    rfl
  rw [he]
  unfold A
  rw [branch_action,vector_rescale,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (outProb_nn _ _ _ _)]

theorem own_split : splitsAs (triChannel K.toTri) (marginal s i) (outProb K i s)
    (fun x => marginal (advance K i s x) i) := by
  intro x T
  rw [marginal_obs,marginal_obs,scaled_obs,site_adjoint]
  let A := triangular K.toTri x
  change vectorState (phaseKet s) (siteHom i (adjoint A)*siteHom i T*siteHom i A) =
    vectorState (phaseKet s) (siteHom i (adjoint A*T*A))
  rw [← (siteHom i).map_mul, ← (siteHom i).map_mul]

theorem spectator_mean {j : ι} (h : j ≠ i) (T : Qubit →L[ℂ] Qubit) :
    (∑ x, outProb K i s x*obs (marginal (advance K i s x) j) T) = obs (marginal s j) T := by
  simp only [marginal_obs,scaled_obs]
  have ht (x) : adjoint (atSite i (triangular K.toTri x)) * atSite j T *
      atSite i (triangular K.toTri x) =
      siteHom i (adjoint (triangular K.toTri x)*triangular K.toTri x) * atSite j T := by
    rw [mul_assoc,(site_commute h _ _).eq,← mul_assoc,site_adjoint,map_mul]
    rfl
  have he : (∑ x, adjoint (triangular K.toTri x)*triangular K.toTri x) = 1 :=
    (triChannel K.toTri).complete
  simp_rw [ht]
  rw [← map_sum,← sum_mul,← map_sum,he,map_one,one_mul]

end
end S7
