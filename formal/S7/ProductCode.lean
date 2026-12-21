module

public import S7.TensorLaw
public import S7.GroupCode

/-! Application of the finite and asymptotic codes to constructed
spectra. Types may vary from one position to another. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology
noncomputable section
variable {D H W : Type} [Fintype D] [Fintype W] [Nonempty W] [DecidableEq W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {n m r N M : ℕ} (F : Fin r → Fin N → Flags W (Register D) n m)
    (h : Fintype.card (Fin m) = Fintype.card D)
    {I : JointInput (fun j => tensorFlags (F j) h) (H →L[ℂ] H)}
    (x : (Fin N → W) → H) (φ : H) (C : Controls (Fin N → W) H r)
    (hv : ∀ w, I.ρ w = vectorState (x w))
    (hc : ∀ w, correct C w (fun _ => w) (x w) = φ)

include hv hc in
theorem tensor_step {c V ε : ℝ} (ha : 2 ≤ Fintype.card W) (hN : 0 < N)
    (hl : c*log 2 ≤ log (Fintype.card W))
    (hi : ∀ j, N*c*log 2 ≤ ∑ i, chiNat (F j i))
    (hm : ∀ j i, moment (F j i) (chiNat (F j i)) ≤ V) (hM : 0 < M)
    (hs : StepGuarantee r N M c V ε) : Extracts I x φ C M ε := by
  have hw : Fintype.card (Fin N → W) = Fintype.card W^N := by simp
  refine extract_code x φ C hv hc hM (hs I (fun j => ∑ i, chiNat (F j i)) ?_ ?_ hi ?_)
  · rw [hw]
    exact ha.trans (le_self_pow₀ (by omega) hN.ne')
  · rw [hw,Nat.cast_pow,log_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)
  intro j
  rw [tensor_moment]
  exact (sum_le_sum (s:=univ) fun i _ => hm j i).trans_eq (by simp)

omit [Nonempty W] [DecidableEq W] in
theorem list_moment {L : Type} [Fintype L] (G : L → Fin r → Flags W (Register D) n m) :
    ∃ V : ℝ, ∀ l j, moment (G l j) (chiNat (G l j)) ≤ V := by
  obtain ⟨V,hV⟩ := (Set.finite_range (fun z : L × Fin r =>
    moment (G z.1 z.2) (chiNat (G z.1 z.2)))).bddAbove
  exact ⟨V,fun l j => hV ⟨(l,j),rfl⟩⟩

theorem list_code {L : Type} [Fintype L] (G : L → Fin r → Flags W (Register D) n m)
    (ha : 2 ≤ Fintype.card W) {R c : ℝ} (hR : 0 ≤ R) (hg : R = 0 ∨ R < c)
    (hl : c*log 2 ≤ log (Fintype.card W)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ (N : ℕ) (t : Fin N → L), 0 < N → (∀ j, N*c*log 2 ≤ ∑ i, chiNat (G (t i) j)) →
      ∀ {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
        [FiniteDimensional ℂ B]
        (I : JointInput (fun j => tensorFlags (fun i => G (t i) j) h) (B →L[ℂ] B))
        (x : (Fin N → W) → B) (φ : B) (C : Controls (Fin N → W) B r),
        (∀ w, I.ρ w = vectorState (x w)) →
        (∀ w, correct C w (fun _ => w) (x w) = φ) →
        Extracts I x φ C (2^⌊N*R⌋₊) (e N) := by
  obtain ⟨V,hV⟩ := list_moment G
  obtain ⟨e,he,hs⟩ := step_guarantee r V hR hg
  refine ⟨e,he,?_⟩
  intro N t hN hi B _ _ _ _ I x φ C hv hc
  exact tensor_step (fun j i => G (t i) j) h x φ C hv hc ha hN hl hi
    (fun _ _ => hV _ _) (by positivity) (hs N hN)

end
end S7
