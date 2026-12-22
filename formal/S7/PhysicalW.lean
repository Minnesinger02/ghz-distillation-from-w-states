module

public import S7.Achievability
public import S7.TraceProtocol

/-! Relate the W input vector (local qubits indexed by Fin 2) to the
Boolean row contraction in the product-overlap estimate. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}

def boolWire (n : ℕ) : Word n ≃ (Fin n → Bit) :=
  Equiv.piCongrRight (fun _ => finTwoEquiv.symm)

def locationWord (a : Fin n → ι) (j : ι) : Word n := fun t => decide (j = a t)

omit [Fintype ι] in
theorem location_bit (a : Fin n → ι) (j : ι) (t : Fin n) :
    boolWire n (locationWord a j) t = excited (a t) j := by
  change finTwoEquiv.symm (decide (j = a t)) = _
  by_cases h : j = a t
  · simp [excited,h]; rfl
  simp [excited,h]; rfl

theorem raw_locations (n : ℕ) (A : ι → Word n → ℂ) :
    rawW n A = ∑ a : Fin n → ι, ∏ j, A j (locationWord a j) := by
  induction n with
  | zero =>
    rw [rawW, Fintype.sum_unique]
    exact prod_congr rfl fun j _ => congrArg (A j) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [rawW,← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => ι)),Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [ih]
    refine sum_congr rfl fun a _ => prod_congr rfl fun j _ => congrArg (A j) ?_
    funext t
    cases t using Fin.cases <;> simp [locationWord,Fin.consEquiv]

theorem sqrt_power_s7 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x^n) = (√x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,sqrt_mul (by positivity),ih,pow_succ]

theorem initial_expansion (hp : 0 < p) (n : ℕ) :
    blockState (copies n (initial p)) =
    (↑(√((p:ℝ)^n)) : ℂ)⁻¹ •
      ∑ a : Fin n → Fin p, EuclideanSpace.single
        (fun j => boolWire n (locationWord a j)) (1:ℂ) := by
  ext z
  let u := (↑(√(1/(p:ℝ))) : ℂ)
  have hc : u^n = (↑(√((p:ℝ)^n)) : ℂ)⁻¹ := by
    simp [u,one_div,sqrt_inv,sqrt_power_s7 (Nat.cast_nonneg p),inv_pow]
  change (∏ t, psi (initial p) (fun j => z j t)) = _
  rw [← hc,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
  simp_rw [initial_vector hp,WithLp.ofLp_sum,Finset.sum_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  let w := fun j => boolWire n (locationWord a j)
  by_cases h : z = w
  · subst z
    have he (t : Fin n) : (fun j => w j t) = excited (a t) := funext fun j => location_bit a j t
    simp only [he,EuclideanSpace.single,PiLp.single_apply,ite_true,prod_const,card_univ,
      Fintype.card_fin]
    simp [w,u]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hj
    have hh : (fun i => z i t) ≠ excited (a t) :=
      fun hv => ht ((congrFun hv j).trans (location_bit a j t).symm)
    rw [prod_eq_zero (mem_univ t) (by simp [hh])]
    change 0 = u^n * EuclideanSpace.single w (1:ℂ) z
    simp [h]

end
end S7
