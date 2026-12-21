module

public import S7.QubitMarginal

/-! The determinant calculation applies to the actual eigenvalues, in
either order and with no condition on the rank. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {A : Qubit →L[ℂ] Qubit} {a : ℝ} {z : ℂ}

theorem qubit_poly (h : QForm A z a) (ha : 0 ≤ a) (x : Qubit) :
    A (A x) - A x + ((a*(1-a-‖z‖^2):ℝ):ℂ) • x = 0 := by
  have hz : z*conj z = (‖z‖:ℂ)^2 := Complex.mul_conj' z
  have hs : (↑(√a):ℂ)^2 = a := by rw [← Complex.ofReal_pow,sq_sqrt ha]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta,Fin.reduceFinMk,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,PiLp.zero_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_pow,(h (A x)).1,(h (A x)).2,(h x).1,(h x).2]
  · linear_combination ((↑(√a):ℂ)^2*x 0)*hz + ((‖z‖:ℂ)^2*x 0)*hs
  · linear_combination ((↑(√a):ℂ)^2*x 1)*hz + ((‖z‖:ℂ)^2*x 1)*hs

theorem eigen_quad (hp : 0 ≤ A) (h : QForm A z a) (ha : 0 ≤ a)
    (j : Fin (Module.finrank ℂ Qubit)) :
    (spectralData A hp).p j*(1-(spectralData A hp).p j) = a*(1-a-‖z‖^2) := by
  let P := spectralData A hp
  let p := P.p j
  let x := P.e j
  have he : A x = (p:ℂ) • x :=
    (IsSelfAdjoint.of_nonneg hp).isSymmetric.apply_eigenvectorBasis rfl j
  have hh := qubit_poly h ha x
  rw [he,map_smul,he,smul_smul,← sub_smul,← add_smul] at hh
  have hn : x ≠ 0 := P.e.orthonormal.ne_zero j
  have hz := (smul_eq_zero.mp hh).resolve_right hn
  change p*(1-p) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -hz

theorem binary_spectrum {p q d : ℝ} (hn : p+q = 1) (hd : p*(1-p) = d) :
    negMulLog p + negMulLog q = f d * log 2 := by
  rw [f,bits,div_mul_cancel₀ _ log_two_pos.ne',binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    smallRoot,show 1-4*d = (1-2*p)^2 by rw [← hd]; ring,sqrt_sq_eq_abs]
  rcases le_total 0 (1-2*p) with h|h
  · rw [abs_of_nonneg h,show (1-(1-2*p))/2 = p by ring,show 1-p = q by linarith]
  rw [abs_of_nonpos h,show (1- -(1-2*p))/2 = q by linarith,show 1-q = p by linarith,add_comm]

theorem qubit_entropy (hp : 0 ≤ A) (h : QForm A z a) (ha : 0 ≤ a)
    (hn : trState A 1 = 1) : vonNeumann A hp = f (a*(1-a-‖z‖^2))*log 2 := by
  let e : Fin 2 ≃ Fin (Module.finrank ℂ Qubit) := finCongr (by rw [finrank_euclideanSpace_fin])
  rw [← spectral_obs A hp,obs_one,← e.sum_comp,Fin.sum_univ_two] at hn
  rw [vonNeumann,vEntropy,← e.sum_comp,Fin.sum_univ_two]
  exact binary_spectrum hn (eigen_quad hp h ha (e 0))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w_entropy (i : ι) (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hz : ‖z‖^2 = 1-∑ j, b j) :
    vonNeumann (reduceTo i (wKet z b)) (reduce_pos _ _) = partyS univ b i := by
  have hx := w_unit z b hb hz
  rw [qubit_entropy _ (w_marginal i z b (hb i) hx) (hb i),partyS,hz,
    sum_erase_eq_sub (mem_univ i),show 1-b i-(1-∑ j, b j) = (∑ j, b j)-b i by ring]
  rw [reduce_trace]
  change vectorState (wKet z b) (siteHom i 1) = _
  rw [map_one,vector_one,hx,one_pow]

end
end S7
