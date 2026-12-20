module

public import S7.Invariant

/-! Finite, possibly history-dependent instrument trees. A collection
acts on any real observable of a W factor. This lets independent classes
be split, regrouped and combined by linearity. -/
@[expose] public section
namespace S7
open Real Finset
noncomputable section

abbrev Obs (ι : Type) := (ι → ℝ) → ℝ
abbrev Collection (ι : Type) := Obs ι → ℝ

variable {ι κ : Type} [DecidableEq ι] [Fintype κ]

def evalAt (a : ι → ℝ) : Collection ι := fun f => f a
def mix (p : κ → ℝ) (X : κ → Collection ι) : Collection ι := fun f => ∑ z, p z * X z f
def ent (P : Finset ι) (j : ι) : Obs ι := fun a => partyS P a j

/-- At a node we remove the sender's own entropy change from the
receiver accounting. Later choices may depend on the full history. -/
def own (K : Tri κ) (P : Finset ι) (i : ι) (a : ι → ℝ) (D : κ → ι → ℝ) (j : ι) :=
  (if j = i then partyS P a i -
    ∑ z, born K P i a z * partyS P (child K P i a z) i else 0) +
    ∑ z, born K P i a z * D z j

inductive Trial (P : Finset ι) : (ι → ℝ) → Collection ι → (ι → ℝ) → Prop where
  | leaf {a : ι → ℝ} : Valid P a → Trial P a (evalAt a) 0
  | basis {a b : ι → ℝ} {X : Collection ι} {D : ι → ℝ} :
      Valid P a → Valid P b → SamePairs P a b → Trial P b X D → Trial P a X D
  | measure {κ : Type} [Fintype κ] (K : Tri κ) {a : ι → ℝ} {i : ι}
      {X : κ → Collection ι} {D : κ → ι → ℝ} :
      i ∈ P → Valid P a → (∀ z, Trial P (child K P i a z) (X z) (D z)) →
      Trial P a (mix (born K P i a) X) (own K P i a D)

def recLoss (P : Finset ι) (a : ι → ℝ) (X : Collection ι) (D : ι → ℝ) :=
  ∑ j ∈ P, (partyS P a j - X (ent P j) - D j)

variable {P : Finset ι} {i : ι} {a : ι → ℝ} {X : Collection ι} {D : ι → ℝ}

theorem rec_split (K : Tri κ) (hi : i ∈ P) (a : ι → ℝ)
    (X : κ → Collection ι) (D : κ → ι → ℝ) :
    recLoss P a (mix (born K P i a) X) (own K P i a D) =
    ((∑ j ∈ P.erase i, partyS P a j) -
      ∑ z, born K P i a z * ∑ j ∈ P.erase i, partyS P (child K P i a z) j) +
      ∑ z, born K P i a z * recLoss P (child K P i a z) (X z) (D z) := by
  let p := born K P i a
  let b := child K P i a
  have h1 : (∑ j ∈ P, mix p X (ent P j)) = ∑ z, p z * ∑ j ∈ P, X z (ent P j) := by
    unfold mix; simp_rw [mul_sum]; rw [sum_comm]
  have h2 : (∑ j ∈ P, own K P i a D j) =
      (partyS P a i - ∑ z, p z * partyS P (b z) i) + ∑ z, p z * ∑ j ∈ P, D z j := by
    unfold own
    rw [sum_add_distrib,sum_ite_eq' _ i,ite_eq_left hi,sum_comm (s:=P)]
    simp_rw [mul_sum]
    rfl
  unfold recLoss
  rw [sum_sub_distrib,sum_sub_distrib,h1,h2,sum_erase_eq_sub hi]
  simp_rw [sum_erase_eq_sub hi,sum_sub_distrib,mul_sub,sum_sub_distrib]
  unfold p b
  ring

theorem trial_bound (hr : 2 ≤ P.card) (h : Trial P a X D) :
    X (potential P) ≤ potential P a ∧ recLoss P a X D ≤
      ((P.card:ℝ)-1)*(potential P a-X (potential P)) := by
  induction h with
  | leaf h => simp [evalAt,recLoss,ent]
  | @basis a b X D ha hb he _ ih =>
    have he' : recLoss P a X D = recLoss P b X D :=
      sum_congr rfl fun j hj => by rw [pairs_party he hj]
    rw [he',potential_invariant hr ha hb he]
    exact ih
  | @measure κ _ K a i X D hi hv _ ih =>
    constructor
    · exact le_trans (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z).1 (born_nn K hi hv z)) (potential_average K hr hi hv)
    rw [rec_split K hi]
    have H := sum_le_sum (s:=univ) fun z _ =>
      mul_le_mul_of_nonneg_left (ih z).2 (born_nn K hi hv z)
    simp_rw [mul_left_comm (born K P i a _) ((P.card:ℝ)-1),← mul_sum,
      mul_sub,sum_sub_distrib] at H
    unfold mix
    linarith only [H,branch_loss K hr hi hv]

end
end S7
