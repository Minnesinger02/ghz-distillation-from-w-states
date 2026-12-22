module

public import S7.ChoiPositive
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Choose one measurable positive representative on the entire outcome
space. The columns of its positive square root give a measurable Gram
factorization recovering every entry of every event. -/
@[expose] public section
namespace S7
open MeasureTheory Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {Ω D : Type} [MeasurableSpace Ω] [Fintype D]

theorem choi_positive_version (C : ChoiMeasure Ω D) :
    ∃ F : Ω → D → D → ℂ, Measurable F ∧
    (∀ z, (Matrix.of (F z)).PosSemidef) ∧
    ∀ᵐ z ∂choiReference C, ∀ i j, F z i j = choiRaw C z i j := by
  classical
  let g (i j : D) := (choi_raw_integrable C i j).aestronglyMeasurable
  let F (z : Ω) (i j : D) := (g i j).mk _ z
  have hm : Measurable F := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
    (g i j).stronglyMeasurable_mk.measurable
  have ha : ∀ᵐ z ∂choiReference C, ∀ i j, F z i j = choiRaw C z i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (g i j).ae_eq_mk.symm
  let E : Set Ω := {z | 0 ≤ Matrix.of (F z)}
  have he : MeasurableSet E := by
    have hc : Continuous (fun x : D → D → ℂ => Matrix.of x) :=
      continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
    have hs : IsClosed {x : D → D → ℂ | 0 ≤ Matrix.of x} := isClosed_le continuous_const hc
    exact hm hs.measurableSet
  refine ⟨E.indicator F,hm.indicator he,fun z => ?_,?_⟩
  · by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact Matrix.nonneg_iff_posSemidef.mp hz
    · rw [Set.indicator_of_notMem hz]
      exact Matrix.PosSemidef.zero
  · filter_upwards [ha,choi_ae_psd C] with z hz hp
    have h : Matrix.of (F z) = choiRaw C z := Matrix.ext fun i j => hz i j
    have he' : z ∈ E := Matrix.nonneg_iff_posSemidef.mpr (h.symm ▸ hp)
    rw [Set.indicator_of_mem he']
    exact hz

theorem choi_root_measurable [DecidableEq D] {F : Ω → D → D → ℂ} (hm : Measurable F)
    (hp : ∀ z, (Matrix.of (F z)).PosSemidef) (i j : D) :
    Measurable fun z => CFC.sqrt (Matrix.of (F z)) i j := by
  let S := {x : D → D → ℂ | 0 ≤ Matrix.of x}
  let G (z : Ω) : S := ⟨F z,Matrix.nonneg_iff_posSemidef.mpr (hp z)⟩
  have hg : Measurable G := hm.subtype_mk
  have hc : Continuous (fun x : S => Matrix.of x.val) :=
    continuous_matrix fun a b =>
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  have hr : Continuous (fun x : S => CFC.sqrt (Matrix.of x.val)) :=
    (CFC.continuousOn_sqrt (A := Matrix D D ℂ)).comp_continuous hc fun x => x.prop
  have hev : Continuous (fun M : Matrix D D ℂ => M i j) := by
    exact (continuous_apply j).comp (continuous_apply i)
  exact (hev.comp hr).measurable.comp hg

structure ChoiColumns (C : ChoiMeasure Ω D) where
  col : Ω → D → D → ℂ
  meas : ∀ i k, Measurable fun z => col z i k
  summable : ∀ i j, Integrable
    (fun z => ∑ k, col z i k * conj (col z j k)) (choiReference C)
  events : ∀ i j {s}, MeasurableSet s →
    (∫ z in s, ∑ k, col z i k * conj (col z j k) ∂choiReference C) =
      choiEvent C s i j

theorem choi_columns_exist (C : ChoiMeasure Ω D) : Nonempty (ChoiColumns C) := by
  classical
  obtain ⟨F,hm,hp,ha⟩ := choi_positive_version C
  let R (z : Ω) := CFC.sqrt (Matrix.of (F z))
  have h (i j : D) :
      (fun z => ∑ k, R z i k * conj (R z j k)) =ᵐ[choiReference C]
      (fun z => choiRaw C z i j) := by
    filter_upwards [ha] with z hz
    have hh : (R z).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hs : R z * R z = Matrix.of (F z) :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (hp z))
    change (∑ k, R z i k * star (R z j k)) = _
    simp_rw [hh.apply]
    exact (congrArg (fun M : Matrix D D ℂ => M i j) hs).trans (hz i j)
  refine ⟨⟨fun z i k => R z i k,choi_root_measurable hm hp,
    fun i j => (choi_raw_integrable C i j).congr (h i j).symm,?_⟩⟩
  intro i j s hs
  exact (setIntegral_congr_ae hs ((h i j).mono fun _ ht _ => ht)).trans
    (choi_raw_event C i j hs)

end
end S7
