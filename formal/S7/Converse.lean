module

public import S7.WTensor
public import S7.Holder

/-! The product-Kraus inequality (39). The only contraction hypothesis is
trace nonincrease tested on every computational basis string. The reference
budget, diagonal restriction and both Hölder inequalities are proved here. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] {n d : ℕ}

abbrev Rows (ι : Type*) (n d : ℕ) := ι → Fin d → Word n → ℂ
def output (A : Rows ι n d) (k : ι → Fin d) := wOut n (fun i => A i (k i))
def success (A : Rows ι n d) := ∑ k, ‖output A k‖^2
def ghzMass (A : Rows ι n d) := ‖∑ k, output A (fun _ => k)‖^2 / (d:ℝ)
def refMass (A : Rows ι n d) := ∏ i, ∑ k, energy (Fintype.card ι) (A i k)
def basisTNI (A : Z → Rows ι n d) : Prop :=
  ∀ s : ι → Word n, (∑ z, ∏ i, ∑ k, ‖A z i k (s i)‖^2) ≤ 1

theorem success_nn (A : Rows ι n d) : 0 ≤ success A :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem ref_expand (A : Rows ι n d) :
    refMass A = ∑ s : ι → Word n, (∏ i, mass (Fintype.card ι) (s i)) *
      ∏ i, ∑ k, ‖A i k (s i)‖^2 := by
  have he (i) : ∑ k, energy (Fintype.card ι) (A i k) =
      ∑ s, mass (Fintype.card ι) s * ∑ k, ‖A i k s‖^2 := by
    unfold energy
    rw [sum_comm]
    simp_rw [mul_sum]
  unfold refMass
  simp_rw [he]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun s _ => prod_mul_distrib

theorem ref_budget (hr : 3 ≤ Fintype.card ι) (A : Z → Rows ι n d) (ht : basisTNI A) :
    ∑ z, refMass (A z) ≤ 1 := by
  have h1 : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have he := Fintype.prod_sum (fun (_ : ι) (s : Word n) => mass (Fintype.card ι) s)
  simp only [mass_total n h1,prod_const_one] at he
  simp_rw [ref_expand]
  rw [sum_comm]
  refine le_trans ?_ he.ge
  refine sum_le_sum fun s _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => mass_nn h1 _) (ht s)

theorem record_bound (hr : 3 ≤ Fintype.card ι) (hd : 0 < d) (A : Rows ι n d) :
    ((d:ℝ)*ghzMass A)^(Fintype.card ι-1) ≤
      (Fintype.card ι:ℝ)^n * refMass A * success A^(Fintype.card ι-2) := by
  classical
  let m := Fintype.card ι-2
  let b := fun k => ‖output A (fun _ => k)‖
  let g : ι ⊕ Fin m → Fin d → ℝ :=
    Sum.elim (fun i k => energy (Fintype.card ι) (A i k)) (fun _ k => b k^2)
  have hc : Fintype.card (ι ⊕ Fin m) = 2*(Fintype.card ι-1) := by
    simp only [Fintype.card_sum,Fintype.card_fin,m]; omega
  have he : Fintype.card ι-1 = m+1 := by unfold m; omega
  have h1 : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have hp := zero_lt_one.trans_le h1
  have hg (i k) : 0 ≤ g i k := by
    cases i with
    | inl i => exact energy_nn h1 _
    | inr i => exact sq_nonneg _
  have hterm (k) : b k ^ Fintype.card (ι ⊕ Fin m) ≤
      (Fintype.card ι:ℝ)^n * ∏ i, g i k := by
    rw [hc,pow_mul,he,pow_succ',Fintype.prod_sum_type]
    simp only [g,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wOut_bound hr n (fun i => A i k)) (by positivity)
  have H := holder_power (by omega) (pow_pos hp n) b g (fun _ => norm_nonneg _) hg hterm
  rw [hc,pow_mul,Fintype.prod_sum_type] at H
  simp only [g,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin] at H
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hdiag : ∑ k, b k^2 ≤ success A := by
    exact sum_le_sum_of_injOn (fun k _ => k) (fun _ _ _ _ e => congrFun e j)
      (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  rw [ghzMass,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  refine (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le _ _) 2) _).trans (H.trans ?_)
  rw [← mul_assoc]
  have hs : 0 ≤ refMass A := prod_nonneg fun _ _ => sum_nonneg fun _ _ => energy_nn h1 _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
    hdiag m) (mul_nonneg (pow_pos hp _).le hs)

def prob (A : Z → Rows ι n d) := ∑ z, success (A z)
def fidelity (A : Z → Rows ι n d) := (∑ z, ghzMass (A z)) / prob A

theorem product_overlap (hr : 3 ≤ Fintype.card ι) (hd : 0 < d)
    (A : Z → Rows ι n d) (ht : basisTNI A) (hp : 0 < prob A) :
    prob A * fidelity A ^ (Fintype.card ι-1) ≤
      (Fintype.card ι:ℝ)^n / (d:ℝ)^(Fintype.card ι-1) := by
  let m := Fintype.card ι-2
  let g : Unit ⊕ Fin m → Z → ℝ :=
    Sum.elim (fun _ z => refMass (A z)) (fun _ z => success (A z))
  let v := fun z => (d:ℝ)*ghzMass (A z)
  have h1 : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have hc : Fintype.card (Unit ⊕ Fin m) = Fintype.card ι-1 := by
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,m]; omega
  have hg (i z) : 0 ≤ g i z := by
    cases i with
    | inl i => exact prod_nonneg fun _ _ => sum_nonneg fun _ _ => energy_nn h1 _
    | inr i => exact success_nn _
  have hv (z) : 0 ≤ v z := by unfold v ghzMass; positivity
  have hterm (z) : v z ^ Fintype.card (Unit ⊕ Fin m) ≤
      (Fintype.card ι:ℝ)^n * ∏ i, g i z := by
    rw [hc,Fintype.prod_sum_type]
    simpa [v,g,m,mul_assoc] using record_bound hr hd (A z)
  have hC := pow_pos (zero_lt_one.trans_le h1) n
  have H := holder_power (by omega) hC v g hv hg hterm
  rw [hc,Fintype.prod_sum_type] at H
  simp only [g,v,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_unit,pow_one,← mul_sum] at H
  have he : ∑ z, ghzMass (A z) = prob A*fidelity A := (mul_div_cancel₀ _ hp.ne').symm
  rw [he,mul_pow,mul_pow,show Fintype.card ι-1 = m+1 by unfold m; omega,
    pow_succ (prob A)] at H
  rw [le_div_iff₀ (by positivity),show Fintype.card ι-1 = m+1 by unfold m; omega]
  apply le_of_mul_le_mul_right _ (pow_pos hp m)
  rw [show prob A*fidelity A^(m+1)*(d:ℝ)^(m+1)*prob A^m =
    (d:ℝ)^(m+1)*(prob A^m*prob A*fidelity A^(m+1)) by ring]
  exact H.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_pos hp m).le
    (ref_budget hr A ht)) hC.le)

end
end S7
