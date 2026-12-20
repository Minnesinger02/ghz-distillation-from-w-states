module

public import S7.Blocks
public import S7.Concentration
public import S7.Margins

/-! Integer yields, polynomial accuracy and the quadratic grid used in
the uniform estimate. The concentration theorem uses 2aK ≤ t in place
of the Bernstein constant in the manuscript. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section

def groupBits (s t a : ℝ) := ⌊(s-t-a)/log 2⌋₊

theorem group_round {s t a : ℝ} {N : ℕ} (hs : s ≤ N*log 2) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    groupBits s t a ≤ N ∧ s/log 2-(groupBits s t a:ℝ) ≤ 1+(t+a)/log 2 ∧
      (0 < groupBits s t a → ((2^groupBits s t a:ℕ):ℝ) ≤ exp (s-t-a)) := by
  have h2 := log_two_pos
  unfold groupBits
  refine ⟨Nat.floor_le_of_le ((div_le_iff₀ h2).mpr (by linarith)),?_,?_⟩
  · have he := Nat.lt_floor_add_one ((s-t-a)/log 2)
    rw [sub_div,sub_div] at he
    rw [add_div,sub_div,sub_div]
    linarith
  intro hg
  have h := Nat.floor_le (show 0 ≤ (s-t-a)/log 2 from
    zero_le_one.trans (Nat.floor_pos.mp hg))
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact (le_div_iff₀ h2).mp h

theorem product_code {E A W ι Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype W] [DecidableEq W] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {n m r M : ℕ} {F : Fin r → Flags W E n m} (I : JointInput F A) (s : Fin r → ℝ)
    (p x : Fin r → ι → Ω → ℝ) {t a K : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hp : ∀ j i k, 0 ≤ p j i k) (hs : ∀ j i, ∑ k, p j i k = 1)
    (hm : ∀ j i, ∑ k, p j i k*x j i k = 0) (hb : ∀ j i k, |x j i k| ≤ K)
    (h1 : ∀ j, 4*a*sumVar (p j) (x j) ≤ t^2) (h2 : 2*a*K ≤ t)
    (hlaw : ∀ j, lowTail (F j) (s j-t) = badMass (p j) (x j) t)
    (hd : M ∣ Fintype.card W) (hL : 2 ≤ Fintype.card W) (hM : 0 < M)
    (hsize : ∀ j, (M:ℝ) ≤ exp (s j-t-a)) :
    HasCode I M (√(20*r*exp (-a))) := by
  refine code_relax (code_bins I (fun j => s j-t) hM
    (Nat.le_of_dvd (by omega) hd)) ?_
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.cast_zero,zero_div,zero_add]
  apply sqrt_le_sqrt
  have he : 2*(∑ _j : Fin r, (2*exp (-a)+8*exp (-a))) = 20*r*exp (-a) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  refine le_trans ?_ he.le
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
  rw [hlaw]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (product_tail _ _ (hp j) (hs j) (hm j) ht ha (hb j) (h1 j) h2) (by norm_num))
    (packing_slack hL (hsize j))

theorem compose_polynomial {c N r : ℝ} (hn : 2 ≤ N) (hr' : r ≤ N) :
    N * √(20*r*exp (-((2*c+10)*log N))) ≤ N ^ (-c) := by
  have hp : 0 < N := by linarith
  have hd : exp (-((2*c+10)*log N)) = (N ^ (-c))^2 / N^10 := by
    rw [rpow_def_of_pos hp,← exp_nat_mul,show N^10 = exp (10*log N) by
      rw [show (10:ℝ) = ↑(10:ℕ) by norm_num,exp_nat_mul,exp_log hp]]
    rw [← exp_sub]
    push_cast
    congr 1
    ring
  have hx : 20*r ≤ N^8 := by
    have h := pow_le_pow_left₀ (by norm_num) hn 7
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  rw [hd,← le_div_iff₀' hp]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    (by positivity)).trans_eq ?_
  field_simp

def quadLevel (r T i : ℝ) := (i/T)^2/r

theorem quadratic_grid {r : ℝ} {T : ℕ} (hr : 0 < r) (hT : 0 < T) :
    (∑ k ∈ range T, (quadLevel r T (k+1)-quadLevel r T k)^3 / quadLevel r T (k+1)) ≤
      8/(r^2*(T:ℝ)^2) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast hT
  have hstep (k : ℕ) : (quadLevel r T ((k:ℝ)+1)-quadLevel r T k)^3 /
      quadLevel r T ((k:ℝ)+1) ≤ 8*((k:ℝ)+1)/(r^2*(T:ℝ)^4) := by
    unfold quadLevel
    field_simp
    ring_nf
    linarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
  have h := sum_le_sum (s:=range T) fun k hk => (hstep k).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (k:ℝ)+1 ≤ T by exact_mod_cast mem_range.mp hk) (by norm_num)) (by positivity))
  exact h.trans_eq (by rw [sum_const,card_range,nsmul_eq_mul]; field_simp)

end
end S7
