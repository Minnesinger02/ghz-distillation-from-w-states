module

public import S7.Circuit

/-! The labels of a round are ordered by the physical owners of the wires.
All regroupings use one bijection per laboratory, even when consecutive
broadcasts come from different senders. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

abbrev Digit (m : ℕ) := Fin (2^m)
abbrev Stripe (ι : Type) (m : ℕ) := ι → Digit m

def digitPair {m t l : ℕ} (h : t + l = m) : Digit t × Digit l ≃ Digit m :=
  Fintype.equivOfCardEq (by simp only [Digit, Fintype.card_prod, Fintype.card_fin, ← h, pow_add])

def joinColumns {ι K T U : Type} (e : T × U ≃ K) :
    (ι → T) × (ι → U) ≃ (ι → K) where
  toFun z i := e (z.1 i, z.2 i)
  invFun o := (fun i => (e.symm (o i)).1, fun i => (e.symm (o i)).2)
  left_inv z := by simp
  right_inv o := by funext i; simp

variable {ι K : Type} [DecidableEq ι] {i : ι} {r m t l : ℕ}

def labelOwners (R : Receivers i r) (K : Type) : (ι → K) ≃ K × (Fin r → K) where
  toFun o := (o i, fun j => o (R.sites j))
  invFun ko j := if h : j = i then ko.1 else ko.2 (R.all j h).choose
  left_inv o := by
    funext j
    dsimp only
    split
    · next e => exact congrArg o e.symm
    · next h => exact congrArg o (R.all j h).choose_spec
  right_inv z := by
    apply Prod.ext
    · simp
    funext j
    have h := R.other j
    simp [h]

variable [Fintype ι]

theorem target_entry {d : ℕ} (o : ι → Fin d) (i : ι) :
    target ι d o = if o = (fun _ => o i) then (↑(√(d:ℝ)) : ℂ)⁻¹ else 0 := by
  have he (k : Fin d) : o = (fun _ => k) ↔ o = (fun _ => o i) ∧ o i = k := by
    constructor
    · intro h
      have hi : o i = k := congrFun h i
      exact ⟨by rw [hi]; exact h, hi⟩
    · rintro ⟨h,hi⟩
      rwa [← hi]
  rw [target,PiLp.smul_apply,WithLp.ofLp_sum, Finset.sum_apply,Finset.sum_eq_single (o i)]
  · simp only [EuclideanSpace.single, PiLp.single_apply,smul_eq_mul]
    split <;> simp
  · intro j _ hj
    have h : ¬ o = (fun _ => j) := fun e => hj (he j |>.mp e).2.symm
    simp [h]
  · simp

theorem target_split [Nonempty ι] (h : t + l = m) (p : Stripe ι t) (q : Stripe ι l) :
    target ι (2^m) (joinColumns (digitPair h) (p,q)) =
      target ι (2^t) p * target ι (2^l) q := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  let e := digitPair h
  let o := joinColumns e (p,q)
  have eq : o = (fun _ => o i) ↔ p = (fun _ => p i) ∧ q = (fun _ => q i) := by
    constructor
    · intro ho
      have hu (j : ι) : (p j, q j) = (p i, q i) := e.injective (congrFun ho j)
      exact ⟨funext (fun j => congrArg Prod.fst (hu j)), funext (fun j => congrArg Prod.snd (hu j))⟩
    · rintro ⟨hp,hq⟩
      funext j
      exact congrArg e (Prod.ext (congrFun hp j) (congrFun hq j))
  change target ι (2^m) o = _
  rw [target_entry o i,target_entry p i,target_entry q i]
  have hp : ((2^m:ℕ):ℝ) = ((2^t:ℕ):ℝ)*((2^l:ℕ):ℝ) := by rw [← h,pow_add,Nat.cast_mul]
  rw [hp,Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_inv]
  split_ifs <;> first | rfl | simp only [mul_zero,zero_mul]
  all_goals tauto

theorem target_zero [Nonempty ι] (o : Stripe ι 0) :
    target ι (2^0) o = 1 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hc : o = (fun _ => o i) := by
    funext j
    exact Fin.ext (by have := (o j).isLt; have h := (o i).isLt; simp at this h; omega)
  rw [target_entry o i, ite_eq_left hc]
  simp

theorem target_owners (R : Receivers i r) (p : Stripe ι m) :
    target ι (2^m) p = if (fun j => p (R.sites j)) = (fun _ => p i)
    then (↑(√(Fintype.card (Digit m) : ℝ)) : ℂ)⁻¹ else 0 := by
  have eq : p = (fun _ => p i) ↔ (fun j => p (R.sites j)) = (fun _ => p i) := by
    constructor
    · intro h
      exact funext fun j => congrFun h _
    intro h
    exact (labelOwners R _).injective (Prod.ext rfl h)
  rw [target_entry p i, Fintype.card_fin]
  split_ifs <;> first | rfl | tauto

end
end S7
