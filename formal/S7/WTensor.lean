module

public import S7.WNorm
public import S7.Instrument

/-! Section 8 on concrete complex rows indexed by n-bit strings. A row
is arbitrary on the full local input space, including across copies. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
abbrev Word (n : ℕ) := Fin n → Bool

def bern (r : ℝ) (b : Bool) := if b then 1/r else (r-1)/r
def mass {n : ℕ} (r : ℝ) (s : Word n) := ∏ i, bern r (s i)
def energy {n : ℕ} (r : ℝ) (A : Word n → ℂ) := ∑ s, mass r s * ‖A s‖^2

theorem mass_nn {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (s : Word n) : 0 ≤ mass r s := by
  have hp := zero_lt_one.trans_le hr
  exact prod_nonneg fun i _ => by unfold bern; split <;> apply div_nonneg <;> linarith

theorem mass_total (n : ℕ) {r : ℝ} (hr : 1 ≤ r) : ∑ s : Word n, mass r s = 1 := by
  have hp := zero_lt_one.trans_le hr
  have he : ∑ b, bern r b = 1 := by
    rw [Fintype.sum_bool]
    simp only [bern, Bool.false_eq_true, ite_true, ite_false]
    field_simp
    ring
  simpa only [mass,he,prod_const_one] using!
    (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => bern r b)).symm

theorem energy_nn {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (A : Word n → ℂ) :
    0 ≤ energy r A := sum_nonneg fun s _ => mul_nonneg (mass_nn hr s) (sq_nonneg _)

def sliceRow {n : ℕ} (A : Word (n+1) → ℂ) (b : Bool) (s : Word n) := A (Fin.cons b s)

theorem energy_split {n : ℕ} (r : ℝ) (A : Word (n+1) → ℂ) :
    energy r A = rowMix r (energy r (sliceRow A false)) (energy r (sliceRow A true)) := by
  have h (b : Bool) : (∑ s : Word n, mass r (Fin.cons b s) * ‖A (Fin.cons b s)‖^2) =
      bern r b * energy r (sliceRow A b) := by
    unfold energy sliceRow
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    unfold mass
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]
  unfold energy at *
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
    Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ s : Word n, mass r (Fin.cons true s) * ‖A (Fin.cons true s)‖^2) +
      (∑ s : Word n, mass r (Fin.cons false s) * ‖A (Fin.cons false s)‖^2) = _
  rw [h,h]
  simp only [bern, Bool.false_eq_true, ite_true, ite_false,rowMix]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contraction against the unnormalized sum over the excited party at
each copy. The factor r^(-n/2) is inserted once, in `wOut`. -/
def rawW : (n : ℕ) → (ι → Word n → ℂ) → ℂ
  | 0, A => ∏ i, A i (fun _ => false)
  | n+1, A => ∑ i : ι, rawW n (fun j => sliceRow (A j) (decide (j=i)))

theorem rawW_bound (hr : 3 ≤ Fintype.card ι) (n : ℕ) (A : ι → Word n → ℂ) :
    ‖rawW n A‖^2 ≤ ((Fintype.card ι:ℝ)^2)^n * ∏ i, energy (Fintype.card ι) (A i) := by
  let r := (Fintype.card ι:ℝ)
  have hr1 : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  induction n with
  | zero =>
    have hz (A : Word 0 → ℂ) : energy r A = ‖A (fun _ => false)‖^2 := by
      rw [energy,Fintype.sum_unique]
      simp [mass]
      exact congrArg (fun s => ‖A s‖) (Subsingleton.elim _ _)
    change _ ≤ (r^2)^0 * ∏ i, energy r (A i)
    simp only [rawW,norm_prod,hz,prod_pow,pow_zero,one_mul,le_refl]
  | succ n ih =>
    let a := fun (j : ι) (b : Bool) => energy r (sliceRow (A j) b)
    let x := fun j => √(a j false)
    let y := fun j => √(a j true)
    let B := fun (i j : ι) => sliceRow (A j) (decide (j=i))
    have ha (j b) : 0 ≤ a j b := energy_nn hr1 _
    have hterm (i : ι) : ‖rawW n (B i)‖ ≤ √((r^2)^n) * (y i * ∏ j ∈ univ.erase i, x j) := by
      have h := le_sqrt_of_sq_le (ih (B i))
      rw [sqrt_mul (by positivity),sqrt_prod _ (fun j _ => energy_nn hr1 _),
        ← mul_prod_erase _ _ (mem_univ i)] at h
      refine h.trans_eq ?_
      congr 1
      refine congrArg₂ (· * ·) (by simp [B,y,a]) (prod_congr rfl fun j hj => ?_)
      simp [B,x,a,(mem_erase.mp hj).1]
    have hu : ‖rawW (n+1) A‖ ≤ √((r^2)^n)*oneAmp x y := by
      rw [rawW,oneAmp,mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => hterm i)
    have h1 := one_bound hr x y (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
    have hx (i) : x i ^ 2 = a i false := sq_sqrt (ha _ _)
    have hy (i) : y i ^ 2 = a i true := sq_sqrt (ha _ _)
    have he (j) : rowMix r (a j false) (a j true) = energy r (A j) :=
      (energy_split r (A j)).symm
    change _ ≤ r^2 * ∏ i, rowMix r (x i ^ 2) (y i ^ 2) at h1
    simp_rw [hx,hy,he] at h1
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
    rw [mul_pow,sq_sqrt (by positivity),pow_succ _ n,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

def wOut (n : ℕ) (A : ι → Word n → ℂ) :=
  rawW n A / (↑(√((Fintype.card ι:ℝ)^n)) : ℂ)

theorem wOut_bound (hr : 3 ≤ Fintype.card ι) (n : ℕ) (A : ι → Word n → ℂ) :
    ‖wOut n A‖ ^ 2 ≤ (Fintype.card ι:ℝ)^n * ∏ i, energy (Fintype.card ι) (A i) := by
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  rw [wOut,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    div_pow,sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  refine (rawW_bound hr n A).trans_eq ?_
  rw [mul_right_comm,← pow_add,← pow_mul,two_mul]

end
end S7
