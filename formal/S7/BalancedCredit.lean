module

public import S7.Sweep
public import S7.Orders

/-! Equation (16). Count the two receiver classes in time order
and subtract the senders' own losses from the telescoping sum.
The sparse weights preserve the resulting credit for every receiver. -/
@[expose] public section
namespace S7
open Real Equiv Finset
noncomputable section

def others (b k : ℕ) (x y : ℝ) := b*x-k*(x-y)
def early (b k : ℕ) (x y : ℝ) :=
  (f (y*(others b k x y+(x-y)))-f (y*others b k x y))*log 2
def late (b k : ℕ) (x y : ℝ) :=
  (f (x*others b k x y)-f (x*(others b k x y-(x-y))))*log 2
def receiverSum (b k : ℕ) (x y : ℝ) :=
  k*early b k x y+((b:ℝ)-k)*late b k x y

theorem balanced_identity (b : ℕ) (x y : ℝ) :
    (∑ k : Fin (b+1), receiverSum b k x y)/(b:ℝ) = balanced b x y := by
  let A := fun k : ℕ => (k*f (y*(others b k x y+(x-y)))+
    ((b:ℝ)+1-k)*f (x*others b k x y))*log 2
  have hstep (k : ℕ) : receiverSum b k x y =
      (A k-A (k+1))-phi x y (others b k x y) := by
    have hz : others b (k+1) x y = others b k x y-(x-y) := by
      unfold others; push_cast; ring
    unfold receiverSum early late A phi
    rw [hz,sub_add_cancel]
    push_cast
    ring
  have h0 : A 0 = ((b:ℝ)+1)*f (b*x^2)*log 2 := by
    simp [A,others,show x*(b*x) = b*x^2 by ring]
  have h1 : A (b+1) = ((b:ℝ)+1)*f (b*y^2)*log 2 := by
    have he : y*(others b (b+1) x y+(x-y)) = b*y^2 := by unfold others; push_cast; ring
    simp [A,he]
  have hr : (∑ k ∈ range (b+1), phi x y (others b k x y)) =
      ∑ k ∈ range (b+1), phi x y ((b:ℝ)*y+k*(x-y)) := by
    rw [← sum_range_reflect (fun k => phi x y ((b:ℝ)*y+k*(x-y)))]
    refine sum_congr rfl fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [Nat.add_sub_cancel,Nat.cast_sub hk']
    unfold others
    congr 1
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k => receiverSum b k x y)]
  simp_rw [hstep]
  rw [sum_sub_distrib,hr]
  have ha : ∑ k ∈ range (b+1), (A k-A (k+1)) = A 0-A (b+1) := by
    rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_range_sub,neg_sub]
  rw [ha,h0,h1,balanced,entropyDiff]
  ring

variable {b : ℕ} {ι : Type} [Fintype ι]
def flagLoss (x y : ℝ) (σ : Perm (Fin (b+1))) (k i j : Fin (b+1)) :=
  if σ k = i then (if σ.symm j < k then early b k x y else late b k x y) else 0

def BalancedOrders (σ : ι → Perm (Fin (b+1))) (w : ι → ℝ) : Prop :=
  ∀ k i j, ∑ a, w a * orderFeature (σ a) (k,i,j) =
    if j = i then 1/((b:ℝ)+1) else k.val/(((b:ℝ)+1)*b)

theorem fractional_credit (hb : 2 ≤ b) {σ : ι → Perm (Fin (b+1))} {w : ι → ℝ}
    (h : BalancedOrders σ w) (x y : ℝ) (k i j : Fin (b+1)) (hj : j ≠ i) :
    (∑ a, w a * flagLoss x y (σ a) k i j) =
      receiverSum b k x y / (((b:ℝ)+1)*b) := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hf (a : ι) : flagLoss x y (σ a) k i j =
      orderFeature (σ a) (k,i,i)*late b k x y +
      orderFeature (σ a) (k,i,j)*(early b k x y-late b k x y) := by
    by_cases hi : σ a k = i
    · by_cases he : (σ a).symm j < k <;> simp [flagLoss,orderFeature,hi,hj,he]
    simp [flagLoss,orderFeature,hi]
  simp_rw [hf,mul_add,← mul_assoc]
  rw [sum_add_distrib,← sum_mul,← sum_mul,h,h]
  rw [ite_eq_left rfl,ite_eq_right hj,receiverSum]
  field_simp
  ring

/-- Choose j independently for each group, in particular a receiver
minimizing the information after rounding. Costs are in nats. -/
theorem rounded_sweep (hb : 2 ≤ b) {σ : ι → Perm (Fin (b+1))} {w : ι → ℝ}
    (h : BalancedOrders σ w) (x y : ℝ) (n : ℕ)
    (j : Fin (b+1) → Fin (b+1) → Fin (b+1)) (hj : ∀ k i, j k i ≠ i)
    (m : Fin (b+1) → Fin (b+1) → ℕ) {L fee : ℝ}
    (hd : ∀ a k i, 0 ≤ flagLoss x y (σ a) k i (j k i) ∧ flagLoss x y (σ a) k i (j k i) ≤ L)
    (hm : ∀ k i, (∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ) * flagLoss x y (σ a) k i (j k i)) -
      (m k i:ℝ)*log 2 ≤ fee) :
    (n:ℝ)*balanced b x y - (∑ k, ∑ i, (m k i:ℝ))*log 2 ≤
      ((b:ℝ)+1)*Fintype.card ι*L + ((b:ℝ)+1)^2*fee := by
  let r := (b:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  let D := fun (k i : Fin (b+1)) => (n:ℝ)*(receiverSum b k x y/(r*b)) - (m k i:ℝ)*log 2
  have h1 (k i) : D k i ≤ (∑ a, if σ a k = i then L else 0) + fee := by
    have hv (a) : (n:ℝ)*(w a*flagLoss x y (σ a) k i (j k i)) -
        (⌊(n:ℝ)*w a⌋₊:ℝ)*flagLoss x y (σ a) k i (j k i) ≤ if σ a k = i then L else 0 := by
      by_cases hs : σ a k = i
      · rw [ite_eq_left hs,← mul_assoc,← sub_mul]
        exact (mul_le_of_le_one_left (hd a k i).1
          (by linarith [Nat.lt_floor_add_one (n*w a)])).trans (hd a k i).2
      simp [flagLoss,hs]
    have hh := sum_le_sum (s:=univ) (fun a _ => hv a)
    rw [sum_sub_distrib,← mul_sum,fractional_credit hb h _ _ _ _ _ (hj k i)] at hh
    unfold D r
    linarith only [hh,hm k i]
  have h2 (k : Fin (b+1)) : (n:ℝ)*(receiverSum b k x y/b) - (∑ i, (m k i:ℝ))*log 2 ≤
      (Fintype.card ι:ℝ)*L + r*fee := by
    have hh := sum_le_sum (s:=univ) (fun i _ => h1 k i)
    unfold D at hh
    rw [sum_sub_distrib,sum_add_distrib,← sum_mul,sum_comm] at hh
    simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
      Nat.cast_add,Nat.cast_one,nsmul_eq_mul] at hh
    have he : r*(n*(receiverSum b k x y/(r*b))) = (n:ℝ)*(receiverSum b k x y/b) := by
      have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
      field_simp
    rw [← sum_mul, mul_assoc,he] at hh
    exact hh
  have hh := sum_le_sum (s:=univ) (fun k _ => h2 k)
  rw [sum_sub_distrib,← mul_sum,← sum_div,balanced_identity,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  unfold r
  push_cast
  ring

end
end S7
