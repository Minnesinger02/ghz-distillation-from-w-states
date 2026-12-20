module

public import S7.Reliability

/-! A finite code with the actual integer number of full bins. The
conclusion includes the embedding, local effects, coherent isometry and
a bound tending to zero for a fixed positive gap. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

variable {E A W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype W] [DecidableEq W] {n m r : ℕ}

def HasCode {F : Fin r → Flags W E n m} (I : JointInput F A) (M : ℕ) (ε : ℝ) : Prop :=
  let L := Fintype.card W
  ∃ (u : Fin (L/M) × Fin M ↪ W) (Λ : Fin (L/M) → Fin r → Fin M → (E →L[ℂ] E)),
    (∀ b j k, 0 ≤ Λ b j k) ∧ (∀ b j, ∑ k, Λ b j k = 1) ∧
    (∀ b, ∑ out, star (branchOp I (Λ b) out)*branchOp I (Λ b) out = 1) ∧
    ((L%M:ℕ):ℝ)/L + (∑ b, ((M:ℝ)/L)*coherentError I (Λ b) (fun k => u (b,k))) ≤ ε

theorem code_bins {F : Fin r → Flags W E n m} (I : JointInput F A)
    (a : Fin r → ℝ) {M : ℕ} (hm : 0 < M) (hM : M ≤ Fintype.card W) :
    HasCode I M (((Fintype.card W%M:ℕ):ℝ)/Fintype.card W + √(2*decodeFee F a M)) := by
  let L := Fintype.card W
  have hl := hm.trans_le hM
  have : Nonempty W := Fintype.card_pos_iff.mp hl
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin (L/M)) := Fin.pos_iff_nonempty.mp (Nat.div_pos hM hm)
  obtain ⟨u⟩ : Nonempty (Fin (L/M) × Fin M ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact Nat.div_mul_le_self _ _)
  obtain ⟨σ,Λ,hp,hn,hc,he⟩ := joint_coding I a u
  refine ⟨u.trans σ.toEmbedding,Λ,hp,hn,hc,?_⟩
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  have ht : 1 - ((L/M:ℕ):ℝ)*((M:ℝ)/L) = ((L%M:ℕ):ℝ)/L := by
    rw [← mul_div_assoc,sub_eq_iff_eq_add,← add_div,eq_div_iff hL.ne',one_mul,mul_comm]
    exact_mod_cast (Nat.mod_add_div L M).symm
  simp only [Fintype.card_fin] at he
  change 1-((L/M:ℕ):ℝ)*((M:ℝ)/L) + _ ≤ 1-((L/M:ℕ):ℝ)*((M:ℝ)/L) + _ at he
  rw [ht] at he
  exact he

omit [FiniteDimensional ℂ E] [DecidableEq W] [StarOrderedRing A] in
theorem code_relax {F : Fin r → Flags W E n m} {I : JointInput F A}
    {M : ℕ} {ε η : ℝ} (h : HasCode I M ε) (hle : ε ≤ η) : HasCode I M η := by
  obtain ⟨u,Λ,hp,hn,hc,he⟩ := h
  exact ⟨u,Λ,hp,hn,hc,he.trans hle⟩

theorem block_code {F : Fin r → Flags W E n m} (I : JointInput F A)
    (s : Fin r → ℝ) {N M : ℕ} {V d : ℝ}
    (hN : 0 < N) (hd : 0 < d) (hm : 0 < M) (hL : 2 ≤ Fintype.card W)
    (hl : log M + 2*N*d ≤ log (Fintype.card W))
    (hs : ∀ j, log M + 2*N*d ≤ s j) (hv : ∀ j, moment (F j) (s j) ≤ N*V) :
    HasCode I M (finiteError r N V d) := by
  have ht : (0:ℝ) < N*d := by positivity
  have hp : (0:ℝ) < M := by positivity
  have hw : 0 < (Fintype.card W:ℝ) := by exact_mod_cast (show 0 < Fintype.card W by omega)
  have hM : M ≤ Fintype.card W := by
    exact_mod_cast (log_le_log_iff hp hw).mp (by linarith)
  let a := fun j => s j - N*d
  refine code_relax (code_bins I a hm hM) (add_le_add ?_ (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (fee_bound F a s hL ht (fun _ => by unfold a; linarith)
      (fun j => ?_) hv) (by norm_num))))
  · have he : ((M:ℝ)/Fintype.card W) ≤ exp (-2*N*d) := by
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_div hp.ne' hw.ne',log_exp]
      linarith
    exact (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (Fintype.card W) hm).le)
      hw.le).trans he
  rw [← log_le_log_iff hp (exp_pos _),log_exp]
  unfold a
  linarith [hs j]

end
end S7
