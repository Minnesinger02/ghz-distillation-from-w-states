module

public import S7.LetterBlock
public import S7.JointTrace

/-! The one-broadcast bound, in terms of independent spectral log ratios.
It applies at every integer label size, with no divisibility condition. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {r : ℕ} {R : Receivers i r} (A : ν → Letter R)

abbrev Letter.atom (B : Letter R) := AtomSpace B.W (Fintype.card B.D) (Fintype.card B.D)

def probLess (j : Fin r) (a : ℝ) :=
  ∑ z : ∀ t, (A t).atom,
    if (∑ t, (log (atomP ((A t).spectrum j) (z t)) - log (atomQ ((A t).spectrum j) (z t)))) < a
    then ∏ t, atomWeight ((A t).spectrum j) (z t) else 0

def binError (M : ℕ) (a : Fin r → ℝ) :=
  ((symbols A % M : ℕ) : ℝ) / symbols A + √(2*∑ j, (2*probLess A j (a j) +
    4*((M:ℝ)-1)*(Real.exp (-a j)/(1-(symbols A:ℝ)⁻¹))))

def JointRecovery (M : ℕ) (ε : ℝ) :=
  Extracts (letterInput A) (letterWord A) (letterTarget A) (letterControls A) M ε

theorem recovery_one : JointRecovery A 1 0 :=
  joint_exact _ _ _ (fun _ => rfl) (word_correct A)

theorem recovery_integer {M : ℕ} (hm : 0 < M) (hM : M ≤ symbols A) (a : Fin r → ℝ) :
    JointRecovery A M (binError A M a) := by
  have ht (j : Fin r) : lowTail (mixedSpectrum A j) (a j) = probLess A j (a j) :=
    mixed_word_tail (fun t => (A t).spectrum j) (fun _ => Fintype.card_fin _) (a j)
  have h := joint_trace (I:=letterInput A) _ _ _ (fun _ => rfl) (word_correct A) a hm
    (by rw [alphabet_card]; exact hM)
  simp only [decodeFee,ht,alphabet_card] at h
  exact h

theorem alphabet_two [Nonempty ν] : 2 ≤ Fintype.card (Alphabet A) := by
  obtain ⟨t⟩ := ‹Nonempty ν›
  rw [alphabet_card,symbols]
  exact (A t).two.trans (single_le_prod (f:=fun u => Fintype.card (A u).W) (fun _ _ => Nat.one_le_of_lt Fintype.card_pos) (mem_univ t))

theorem info_le_symbols (j : Fin r) :
    (∑ t, chiNat ((A t).spectrum j)) ≤ log (Fintype.card (Alphabet A)) := by
  rw [alphabet_card,symbols,Nat.cast_prod,Real.log_prod (fun _ _ => by
    exact_mod_cast Fintype.card_pos.ne')]
  refine sum_le_sum fun t _ => ?_
  rw [Letter.spectrum,(letter_flags (R.sites j) (A t).x (A t).unit).choose_spec.2.1]
  exact letter_cap _ _ (A t).unit

theorem recovery_of_credit {c V ε : ℝ} {M : ℕ} [Nonempty ν] [NeZero r] (hm : 0 < M)
    (h : StepGuarantee r (Fintype.card ν) M c V ε)
    (hc : ∀ j, (Fintype.card ν : ℝ)*c ≤ ∑ t, (A t).info j)
    (hv : ∀ j t, moment ((A t).spectrum j) (chiNat ((A t).spectrum j)) ≤ V) :
    JointRecovery A M ε := by
  let s := fun j => ∑ t, chiNat ((A t).spectrum j)
  have hs (j : Fin r) : (Fintype.card ν:ℝ)*c*log 2 ≤ s j := by
    simp only [s,spectrum_info,← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) log_two_pos.le
  refine extract_code (I:=letterInput A) _ _ _ (fun _ => rfl) (word_correct A) hm
    (h (letterInput A) s (alphabet_two A) ((hs 0).trans (info_le_symbols A 0)) hs ?_)
  intro j
  dsimp only [mixedSpectrum,s]
  rw [mixed_word_moment]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun t _ => hv j t)

end
end S7
