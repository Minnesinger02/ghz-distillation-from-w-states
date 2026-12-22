module

public import S7.ReliableInterval

/-! Finiteness of the two operational suprema for general input letters.
This deliberately loose dimension estimate suffices to take real suprema. -/
@[expose] public section
namespace S7
open Real Finset InnerProductSpace
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 750000

variable {b d : ℕ} {X Z ι : Type} [Fintype X] [DecidableEq X] [Fintype Z] [Fintype ι]

theorem diagonal_le_full [Nonempty ι] [DecidableEq ι] (v : ι → Register X) :
    (∑ k, (∏ i, ‖v i k‖)^2) ≤ ∏ i, ∑ k, ‖v i k‖^2 := by
  have hf : Function.Injective (fun k : X => fun _ : ι => k) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact fun _ _ h => congrFun h i
  rw [Fintype.prod_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image (fun k : X => fun _ : ι => k)))
    (fun _ _ _ => prod_nonneg (fun _ _ => sq_nonneg _)))
  rw [sum_image hf.injOn]
  simp_rw [prod_pow]
  exact le_rfl

theorem diagonal_column (hb : 0 < b) (v : Fin (b+1) → Register (Fin d)) :
    ‖∑ k, tensorKet v (fun _ => k)‖^2 ≤ ‖tensorKet v‖^2 := by
  let : Nonempty (Fin b) := Fin.pos_iff_nonempty.mp hb
  let a := fun k => ‖v 0 k‖
  let u := fun k => ∏ i : Fin b, ‖v i.succ k‖
  have h : ‖∑ k, tensorKet v (fun _ => k)‖ ≤ ∑ k, a k * u k := by
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
    change ‖∏ i, v i k‖ = _
    rw [norm_prod, Fin.prod_univ_succ]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((sum_mul_sq_le_sq_mul_sq _ a u).trans ?_)
  have he : ‖tensorKet v‖^2 = ∏ i, ∑ k, ‖v i k‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.prod_sum]
    refine sum_congr rfl fun o _ => ?_
    change ‖∏ i, v i (o i)‖^2 = _
    rw [norm_prod,prod_pow]
  rw [he,Fin.prod_univ_succ]
  exact mul_le_mul_of_nonneg_left (diagonal_le_full (fun i : Fin b => v i.succ))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem diagonal_input (hb : 0 < b)
    {K : Register (Fin (b+1) → X) →L[ℂ] OutSpace (Fin (b+1)) d}
    {L : Fin (b+1) → Wire X (Fin d)} (h : ProductAction K L)
    (x : Register (Fin (b+1) → X)) (hx : ‖x‖ = 1) :
    ‖∑ k, K x (fun _ => k)‖^2 ≤ ∑ s, ‖K (EuclideanSpace.single s 1)‖^2 := by
  let w := fun s : Fin (b+1) → X => EuclideanSpace.single s (1:ℂ)
  let f := fun s => ∑ k, K (w s) (fun _ => k)
  have he : (∑ k, K x (fun _ => k)) = ∑ s, x s * f s := by
    have hex : x = ∑ s, x s • w s := by
      ext s
      simp [w,Pi.single_apply]
    conv_lhs => rw [hex,map_sum]
    simp only [map_smul,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => (mul_sum _ _ _).symm
  have hh : ‖∑ s, x s * f s‖ ≤ ∑ s, ‖x s‖ * ‖f s‖ := by
    simpa only [norm_mul] using norm_sum_le univ (fun s => x s * f s)
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ (fun s => ‖x s‖) (fun s => ‖f s‖)).trans ?_)
  rw [← PiLp.norm_sq_eq_of_L2 _ x,hx,one_pow,one_mul]
  refine sum_le_sum fun s _ => ?_
  unfold f w
  rw [← tensor_column,h]
  exact diagonal_column hb _

theorem dimension_bound (hb : 0 < b) (hd : 0 < d)
    {D : Channel Z (Register (Fin (b+1) → X)) (OutSpace (Fin (b+1)) d)}
    {k : ℕ} (hD : Executes k D)
    (x : Register (Fin (b+1) → X)) (hx : ‖x‖ = 1) :
    (d:ℝ) * vectorState x (pull D (targetTest (Fin (b+1)) d)) ≤
      Fintype.card (Fin (b+1) → X) := by
  obtain ⟨L,_,hL⟩ := hD
  have he (y : OutSpace (Fin (b+1)) d) :
      (d:ℝ)*vectorState y (targetTest (Fin (b+1)) d) = ‖∑ j, y (fun _ => j)‖^2 := by
    rw [targetTest,overlap_effect,target_inner,norm_mul,mul_pow,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _),inv_pow,sq_sqrt (by positivity),
      mul_inv_cancel_left₀ (by positivity)]
  rw [pull_vector,mul_sum]
  simp_rw [he]
  refine (sum_le_sum fun z _ => diagonal_input hb (hL z) x hx).trans ?_
  rw [sum_comm]
  simp [channel_norm]

end
end S7
