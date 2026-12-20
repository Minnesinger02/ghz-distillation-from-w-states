module

public import S7.Joint

/-! One-shot joint recovery in the representation of commuting local
algebras. The real diagonal overlap is computed in the global state.
The final error is the pure-vector overlap bound averaged over full bins
plus the probability of the unassigned positions. -/
@[expose] public section
namespace S7
open Finset CFC Equiv
noncomputable section

variable {E A W B K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype W] [Fintype K]
  {n m r : ℕ}

/-- Representation of the different receiver systems in one global
algebra, with a joint state for each word. The consistency identity is
the definition of the prescribed receiver marginals. -/
structure JointInput (F : Fin r → Flags W E n m) (A : Type)
    [CStarAlgebra A] [PartialOrder A] where
  lift : Fin r → (E →L[ℂ] E) →+* A
  pos : ∀ j, Monotone (lift j)
  commute : ∀ i j, i ≠ j → ∀ X Y, Commute (lift i X) (lift j Y)
  ρ : W → A →+ ℝ
  mono : ∀ w, Monotone (ρ w)
  norm : ∀ w, ρ w 1 = 1
  marginal : ∀ w j X, ρ w (lift j X) = wordState (F j) w X

variable {F : Fin r → Flags W E n m} [CompleteSpace E]

def branchOp (I : JointInput F A) (L : Fin r → K → (E →L[ℂ] E)) (out : Fin r → K) :=
  seqOp r fun j => I.lift j (sqrt (L j (out j)))

theorem branch_complete (I : JointInput F A) (L : Fin r → K → (E →L[ℂ] E))
    (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1) :
    ∑ out, star (branchOp I L out)*branchOp I L out = 1 := by
  refine coherent_isometry (fun j k => I.lift j (sqrt (L j k))) ?_
  intro j
  have he (k) : star (I.lift j (sqrt (L j k))) * I.lift j (sqrt (L j k)) =
      I.lift j (L j k) := by
    have h : 0 ≤ I.lift j (sqrt (L j k)) := (map_zero _).ge.trans (I.pos j (sqrt_nonneg _))
    rw [(IsSelfAdjoint.of_nonneg h).star_eq,← map_mul,sqrt_mul_sqrt_self _ (hp j k)]
  simp_rw [he,← map_sum,hn,map_one]

def realOverlap (I : JointInput F A) (L : Fin r → K → (E →L[ℂ] E)) (u : K → W) :=
  avg fun k => I.ρ (u k) (branchOp I L (fun _ => k))

def coherentError (I : JointInput F A) (L : Fin r → K → (E →L[ℂ] E)) (u : K → W) :=
  Real.sqrt (1 - realOverlap I L u ^ 2)

def binRisk (F : Fin r → Flags W E n m) (L : Fin r → K → (E →L[ℂ] E)) (u : K → W) :=
  (∑ j, ∑ k, wordState (F j) (u k) (1-L j k))/(Fintype.card K:ℝ)

theorem joint_overlap [Nonempty K] (I : JointInput F A) (L : Fin r → K → (E →L[ℂ] E))
    (hp : ∀ j k, 0 ≤ L j k) (hn : ∀ j, ∑ k, L j k = 1) (u : K → W) :
    coherentError I L u ^ 2 ≤ 2*binRisk F L u := by
  have hu (j k) : L j k ≤ 1 := (single_le_sum (f:=L j) (fun i _ => hp j i)
    (mem_univ k)).trans_eq (hn j)
  have hterm (k) : 1-I.ρ (u k) (branchOp I L (fun _ => k)) ≤
      ∑ j, wordState (F j) (u k) (1-L j k) := by
    let X := fun j => I.lift j (sqrt (L j k))
    have h0 (j) : 0 ≤ X j := (map_zero _).ge.trans (I.pos j (sqrt_nonneg _))
    have h1 (j) : X j ≤ 1 := (I.pos j ((sqrt_le_sqrt _ _ (hu j k)).trans_eq sqrt_one)).trans_eq
      (map_one _)
    have hh := (seq_union X h0 h1 (fun i j h => I.commute i j h _ _)).2.2
    have hs (j) : I.lift j (L j k) ≤ X j := I.pos j
      (CStarAlgebra.self_le_sqrt_of_nonneg_of_norm_le_one (hp j k)
        ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (hp j k)).mpr (hu j k)))
    have ha := I.mono (u k) (hh.trans (sum_le_sum fun j _ => sub_le_sub_left (hs j) 1))
    simp only [map_sub,I.norm,map_sum,I.marginal] at ha
    simp_rw [map_sub,word_norm]
    exact ha
  have he : 1-realOverlap I L u ≤ binRisk F L u := by
    have ht := sum_le_sum (s:=univ) fun k _ => hterm k
    rw [sum_comm (s:=univ) (t:=univ),sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
    have hpK : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
    unfold realOverlap binRisk avg
    simpa [sub_div,hpK.ne'] using div_le_div_of_nonneg_right ht hpK.le
  have hz : 0 ≤ binRisk F L u := div_nonneg (sum_nonneg fun j _ =>
    sum_nonneg fun k _ => (map_zero _).ge.trans (word_mono _ _ (sub_nonneg.mpr (hu j k))))
    (Nat.cast_nonneg _)
  unfold coherentError
  rw [Real.sq_sqrt']
  exact max_le (by nlinarith [sq_nonneg (1-realOverlap I L u)]) (by positivity)

def decodeFee (F : Fin r → Flags W E n m) (a : Fin r → ℝ) (M : ℕ) :=
  ∑ j, (2*lowTail (F j) (a j) + 4*((M:ℝ)-1)*(Real.exp (-a j)/(1-(Fintype.card W:ℝ)⁻¹)))

theorem joint_coding [FiniteDimensional ℂ E] [DecidableEq W] [Fintype B] [Nonempty B]
    [DecidableEq K] [Nonempty K] [Nonempty W] (I : JointInput F A)
    (a : Fin r → ℝ) (u : B × K ↪ W) :
    let w := (Fintype.card K:ℝ)/Fintype.card W
    let tail := 1 - (Fintype.card B:ℝ)*w
    ∃ (σ : Perm W) (L : B → Fin r → K → (E →L[ℂ] E)),
      (∀ b j k, 0 ≤ L b j k) ∧ (∀ b j, ∑ k, L b j k = 1) ∧
      (∀ b, ∑ out, star (branchOp I (L b) out)*branchOp I (L b) out = 1) ∧
      tail + (∑ b, w*coherentError I (L b) (fun k => σ (u (b,k)))) ≤
        tail + Real.sqrt (2*decodeFee F a (Fintype.card K)) := by
  intro w tail
  obtain ⟨σ,L,hp,hn,he⟩ := flag_decoder F a u
  let x := fun b k => σ (u (b,k))
  have hv : 0 < (Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : (Fintype.card B:ℝ)*w ≤ 1 := by
    unfold w
    rw [← mul_div_assoc,div_le_iff₀ hv,one_mul]
    exact_mod_cast (by simpa using Fintype.card_le_of_injective u u.injective :
      Fintype.card B * Fintype.card K ≤ Fintype.card W)
  have hs : ∑ _ : B, w ≤ 1 := by simpa using hm
  have hw : 0 ≤ w := div_nonneg hk.le hv.le
  refine ⟨σ,L,hp,hn,fun b => branch_complete I _ (hp b) (hn b),
    full_bin_bound univ (fun _ => w) _ (fun b => binRisk F (L b) (x b)) _ _
      (fun _ _ => hw) hs (fun b _ => joint_overlap I _ (hp b) (hn b) _) ?_⟩
  let D := decodeFee F a (Fintype.card K)
  have hsum : ∑ b, binRisk F (L b) (x b) ≤ (Fintype.card B:ℝ)*D := by
    unfold binRisk
    rw [← sum_div,div_le_iff₀ hk]
    refine he.trans_eq ?_
    rw [← mul_sum,mul_right_comm,← mul_assoc]
    rfl
  have hs' := sum_nonneg (s:=univ) (fun b _ => (sq_nonneg _).trans
    (joint_overlap I _ (hp b) (hn b) (x b)))
  rw [← mul_sum] at hs'
  have hd : 0 ≤ D := by
    have hB : 0 < (Fintype.card B:ℝ) := by exact_mod_cast Fintype.card_pos
    exact nonneg_of_mul_nonneg_right ((nonneg_of_mul_nonneg_right hs' (by norm_num)).trans hsum) hB
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum hw).trans ?_
  rw [← mul_assoc,mul_comm w]
  exact mul_le_of_le_one_left hd hm

end
end S7
