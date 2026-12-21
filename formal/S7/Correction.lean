module

public import S7.Sender

/-! An explicit unitary controlled by the local decoded word. One scalar
phase is applied by the sender. It preserves the relative phases of all
correctly decoded branches, including those with zero vacuum. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {D ι ν : Type} [Fintype D]

def diagUnit (p : D → ℂ) (hp : ∀ z, ‖p z‖ = 1) : Register D ≃ₗᵢ[ℂ] Register D where
  toFun x := WithLp.toLp 2 fun z => p z * x z
  invFun x := WithLp.toLp 2 fun z => (p z)⁻¹ * x z
  left_inv x := by
    ext z
    exact inv_mul_cancel_left₀ (show p z ≠ 0 from norm_ne_zero_iff.mp (by simp [hp])) _
  right_inv x := by
    ext z
    exact mul_inv_cancel_left₀ (show p z ≠ 0 from norm_ne_zero_iff.mp (by simp [hp])) _
  map_add' x y := by ext z; exact mul_add _ _ _
  map_smul' c x := by ext z; exact mul_left_comm _ _ _
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun z _ => ?_
    change ‖p z*x z‖^2 = _
    rw [norm_mul,hp,one_mul]

def phasor (z : ℂ) := if z = 0 then 1 else z / (‖z‖:ℂ)

theorem phasor_unit (z : ℂ) : ‖phasor z‖ = 1 := by
  unfold phasor
  split
  · exact norm_one
  next h => rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr h)]

theorem phasor_apply (z : ℂ) : (phasor z)⁻¹*z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [phasor,ite_eq_right h,inv_div,div_mul_cancel₀ _ h]

def gate (p : ℂ) (b : Bit) := if b = 0 then (1:ℂ) else p

theorem gate_unit (z : ℂ) (b : Bit) : ‖gate (phasor z) b‖ = 1 := by
  unfold gate; split <;> simp [phasor_unit]

variable [Fintype ι] [DecidableEq ι] {i : ι} {a c : ι → ℝ} {r : ℕ}

structure Receivers (i : ι) (r : ℕ) where
  sites : Fin r ↪ ι
  other : ∀ j, sites j ≠ i
  all : ∀ j, j ≠ i → ∃ k, sites k = j

omit [Fintype ι] in
theorem gate_single (R : Receivers i r) (p : ℂ) (j : ι) :
    gate p (excited j i) * (∏ k, gate p (excited j (R.sites k))) = p := by
  by_cases h : j = i
  · subst j
    have hu : (∏ k, gate p (excited i (R.sites k))) = 1 :=
      prod_eq_one fun k _ => by simp [excited,R.other k,gate]
    rw [hu]; simp [gate,excited]
  obtain ⟨k,rfl⟩ := R.all j h
  rw [prod_eq_single k]
  · simp [excited,Ne.symm h,gate]
  · intro l _ hl
    simp [excited,R.sites.injective.ne hl,gate]
  simp

theorem correct_symbol (h : WeakMove i a c) (R : Receivers i r) (b : Bit) (s : ι → Bit) :
    let p := phasor (phaseVac i a c b)
    (p⁻¹*gate p (s i)) * (∏ k, gate p (s (R.sites k))) * branchKet i a c b s = psi c s := by
  dsimp only
  by_cases hz : s = 0
  · subst s
    have he : ‖phaseVac i a c b‖ = √(1-∑ j, c j) :=
      (sqrt_sq (norm_nonneg _)).symm.trans (congrArg sqrt (vacuum_weight h b))
    simp only [Pi.zero_apply,gate,ite_eq_left,prod_const_one,mul_one,branchKet,w_vac,psi,
      phasor_apply,he]
  by_cases he : ∃ j, s = excited j
  · obtain ⟨j,rfl⟩ := he
    rw [mul_assoc _ (gate _ _) (∏ k, _),gate_single R,inv_mul_cancel₀
      (show phasor (phaseVac i a c b) ≠ 0 by
        exact norm_ne_zero_iff.mp (by simp [phasor_unit])),one_mul]
    simp [branchKet,psi,w_exc]
  push Not at he
  simp [branchKet,psi,wKet,hz,he]

end
end S7
