module

public import S7.ChoiAncilla

/-! Start from the event maps of a finite-dimensional completely
positive instrument. Countable additivity is specified by coordinate
measures. No Choi positivity or Kraus representation is assumed. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [Fintype X] [Fintype Y]

def cpExtension (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (A : Matrix (X × Z) (X × Z) ℂ) : Matrix (Y × Z) (Y × Z) ℂ :=
  Matrix.of fun a b => Φ (choiBlock A a.2 b.2) a.1 b.1

structure CPMeasure (Ω X Y : Type) [MeasurableSpace Ω] [Fintype X] [Fintype Y] where
  op : Set Ω → Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ
  law : ∀ A a b, ∃ ν : ComplexMeasure Ω, ∀ s : Set Ω, MeasurableSet s → ν s = op s A a b
  cp : ∀ s : Set Ω, MeasurableSet s → ∀ (R : Type) [Fintype R]
    (A : Matrix (X × R) (X × R) ℂ), A.PosSemidef → (cpExtension (op s) A).PosSemidef
  tni : ∀ A : Matrix X X ℂ, A.PosSemidef → (op Set.univ A).trace.re ≤ A.trace.re

variable [DecidableEq X]

def cpEntry (P : CPMeasure Ω X Y) (a b : X × Y) :=
  Classical.choose (P.law (Matrix.single a.1 b.1 1) a.2 b.2)

theorem cp_entry_apply (P : CPMeasure Ω X Y) (a b : X × Y)
    {s : Set Ω} (hs : MeasurableSet s) :
    cpEntry P a b s = P.op s (Matrix.single a.1 b.1 1) a.2 b.2 :=
  Classical.choose_spec (P.law _ _ _) s hs

theorem cp_event_positive (P : CPMeasure Ω X Y) (s : Set Ω) (hs : MeasurableSet s) :
    (Matrix.of fun i j => cpEntry P i j s).PosSemidef := by
  let x : (X × X) → ℂ := fun p => if p.2 = p.1 then 1 else 0
  let A := Matrix.vecMulVec x (star x)
  have he (i j : X) : choiBlock A i j = Matrix.single i j 1 := by
    ext a b
    simp only [A,choiBlock,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,x,
      Matrix.single_apply]
    split_ifs <;> simp_all
  have hp := (P.cp s hs X A (Matrix.posSemidef_vecMulVec_self_star x)).submatrix
    (Prod.swap : X × Y → Y × X)
  have hm : Matrix.of (fun i j => cpEntry P i j s) =
      (cpExtension (P.op s) A).submatrix Prod.swap Prod.swap := by
    ext i j
    simp only [Matrix.of_apply,cp_entry_apply P _ _ hs,Matrix.submatrix_apply,
      cpExtension,Prod.fst_swap,Prod.snd_swap,he]
  exact hm.symm ▸ hp

def cpChoi (P : CPMeasure Ω X Y) : ChoiMeasure Ω (X × Y) :=
  ⟨cpEntry P,cp_event_positive P⟩

theorem cp_event_map (P : CPMeasure Ω X Y) {s : Set Ω} (hs : MeasurableSet s)
    (A : Matrix X X ℂ) : choiMap (cpChoi P) s A = P.op s A := by
  have he (i j : X) : Matrix.single i j (A i j) = A i j • Matrix.single i j (1:ℂ) := by
    ext a b
    simp [Matrix.single_apply,mul_ite]
  ext a b
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [choiMap,choiEvent,cpChoi,Matrix.of_apply,cp_entry_apply P _ _ hs,
    he,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem cp_choi_tni (P : CPMeasure Ω X Y) : ChoiTNI (cpChoi P) := by
  intro x
  have hp : (choiPure x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have ht : (choiPure x).trace.re = colMass x := by
    simp only [Matrix.trace,Matrix.diag_apply,choiPure,Matrix.of_apply,Complex.re_sum,
      Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,colMass]
  rw [choiMass,cp_event_map P MeasurableSet.univ,← ht]
  simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum] using P.tni _ hp

end
end S7
