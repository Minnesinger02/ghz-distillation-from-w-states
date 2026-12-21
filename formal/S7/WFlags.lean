module

public import S7.WeakMove

/-! No marginal, entropy or flag law is postulated for a weak move. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a c : ι → ℝ} {i j : ι}

abbrev QFlags := Flags Bit Qubit 2 2

def determinantAt (j : ι) (a : ι → ℝ) := a j*∑ k ∈ univ.erase j, a k

structure MatchesMove (i j : ι) (a c : ι → ℝ) (F : QFlags) : Prop where
  actual : ∀ b, reduceTo j (branchKet i a c b) = spectralSum (F.p b) (F.u b)
  credit : chiNat F = partyS univ a j - partyS univ c j
  orth : ∀ w, Orthonormal ℂ (F.u w)
  after : ∀ b k, F.p b k * (1-F.p b k) = determinantAt j c
  before : ∀ k, F.q k * (1-F.q k) = determinantAt j a

theorem pre_entropy (ha : Valid univ a) (j : ι) :
    vonNeumann (reduceTo j (psi a)) (reduce_pos _ _) = partyS univ a j := by
  refine w_entropy j a (fun t => ha.nn t (mem_univ t)) ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (sub_nonneg.mpr ha.norm)]

theorem weak_test (h : WeakMove i a c) (hj : j ≠ i) (T : Qubit →L[ℂ] Qubit) :
    avg (fun b => trState (reduceTo j (branchKet i a c b)) T) = trState (reduceTo j (psi a)) T := by
  have he := congrArg (fun A => trState A T) (mean_marginal h hj)
  rw [show (2:ℂ) • reduceTo j (psi a) = reduceTo j (psi a) + reduceTo j (psi a) from
    two_smul ℂ _] at he
  simp only [trState,ContinuousLinearMap.toLinearMap_add,mul_add,map_add,Complex.add_re] at he
  simp only [avg,Bit,Fin.sum_univ_two,Fintype.card_fin,Nat.cast_ofNat,trState]
  linarith only [he]

theorem eigen_det (a : ι → ℝ) (z : ℂ) (ha : ∀ j, 0 ≤ a j) (hz : ‖z‖^2 = 1-∑ t, a t)
    (j : ι) (k : Fin (Module.finrank ℂ Qubit)) :
    let p := (spectralData (reduceTo j (wKet z a)) (reduce_pos _ _)).p k
    p*(1-p) = determinantAt j a := by
  dsimp only
  rw [eigen_quad _ (w_marginal j z a (ha j) (w_unit z a ha hz)) (ha j),
    hz,determinantAt,sum_erase_eq_sub (mem_univ j)]
  ring

theorem weak_flags (h : WeakMove i a c) (hj : j ≠ i) : ∃ F, MatchesMove i j a c F := by
  obtain ⟨F,hm,hc,ho,hp,hq⟩ := local_flags j _ _ (branch_unit h) (weak_test h hj)
  refine ⟨F,hm,?_,ho,?_,?_⟩
  · have he (b) : vonNeumann (reduceTo j (branchKet i a c b)) (reduce_pos _ _) =
        partyS univ c j :=
      w_entropy j c (fun t => (weak_valid h).nn t (mem_univ t)) (vacuum_weight h b)
    refine hc.trans ?_
    rw [pre_entropy h.ha]
    simp only [he,avg_const]
  · intro b k
    obtain ⟨e,hh⟩ := hp b
    erw [hh]
    exact eigen_det c _ (fun t => (weak_valid h).nn t (mem_univ t)) (vacuum_weight h b) j (e k)
  intro k
  obtain ⟨e,hh⟩ := hq
  erw [hh]
  refine eigen_det a _ (fun t => h.ha.nn t (mem_univ t)) ?_ j (e k)
  rw [Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (sub_nonneg.mpr h.ha.norm)]

end
end S7
