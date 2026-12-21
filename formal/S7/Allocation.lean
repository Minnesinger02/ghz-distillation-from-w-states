module

public import S7.SweepRound

/-! The rounded order allocation is a concrete finite set of input
positions. The same set is used for every sweep. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section
variable {α : Type} [Fintype α] {b n T : ℕ} {σ : α → Perm (Fin (b+1))} {w : α → ℝ}

abbrev Positions (n : ℕ) (w : α → ℝ) := Σ a, Fin ⌊(n:ℝ)*w a⌋₊

theorem allocation (n : ℕ) (hw : ∀ a, 0 < w a) (hs : ∑ a, w a = 1) :
    Fintype.card (Positions n w) ≤ n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hh := sum_le_sum (s:=univ) fun a _ => Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg n) (hw a).le)
  rw [← mul_sum,hs,mul_one] at hh
  exact_mod_cast hh

theorem position_sum (n : ℕ) (w f : α → ℝ) :
    ∑ t : Positions n w, f t.1 = ∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ)*f a := by
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem allocated_group (n : ℕ) (hw : ∀ a, 0 < w a) (h : BalancedOrders σ w)
    (k i : Fin (b+1)) :
    (∑ t : Positions n w, inGroup k i (σ t.1)) ≤ n/((b:ℝ)+1) := by
  rw [position_sum n w (fun a => inGroup k i (σ a))]
  have he : ∑ a, w a * orderFeature (σ a) (k,i,i) = 1/((b+1:ℕ):ℝ) := by
    simpa using h k i i
  simpa using rounded_group σ w n k i hw he

theorem mesh_flag_bound {x y p : ℝ} {l : ℕ} (hp : 1 ≤ p)
    (H : Mesh ((b:ℝ)+1) T l x y) (perm : Perm (Fin (b+1))) (k i j : Fin (b+1)) (hj : j ≠ i) :
    0 ≤ flagLoss x y perm k i j ∧
      flagLoss x y perm k i j ≤ 1024*p*log ((b:ℝ)+1)/(((b:ℝ)+1)^2*T) := by
  have hl : 0 < log ((b:ℝ)+1) := by linarith [H.logR]
  have h0 : 0 < p := by linarith
  by_cases he : perm k = i
  · subst i
    rw [← profile_credit _ _ _ _ _ hj]
    have hc := cell_credit H (profile_move H k perm) hj
    exact ⟨hc.1,hc.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hl.le) (by positivity))⟩
  rw [flagLoss,ite_eq_right he]
  exact ⟨le_rfl,by positivity⟩

variable [DecidableEq α]

theorem rounded_codes {p : ℝ} (hb : 2 ≤ b) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hw : ∀ a, 0 < w a) (h : BalancedOrders σ w) (T : ℕ) :
    let r := (b:ℝ)+1
    ∃ m : ℕ → Fin (b+1) → Fin (b+1) → ℕ,
      Segment (uniformCopies (Positions n w) b T T) (uniformCopies (Positions n w) b T 0)
        b (T*(b+1)^2) (∑ l ∈ range T, ∑ k, ∑ i, m l k i)
        (((T*(b+1)^2:ℕ):ℝ)*groupError p n b) ∧
      ∀ l ∈ range T, ∀ k i, ∃ j, j ≠ i ∧
        (∀ a, 0 ≤ sweepFlag T l (σ a) k i j ∧
          sweepFlag T l (σ a) k i j ≤ 1024*p*log r/(r^2*T)) ∧
        (∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ) * sweepFlag T l (σ a) k i j) -
          (m l k i:ℝ)*log 2 ≤ 1024*p*groupCharge n r T l := by
  intro r
  have hr : 3 ≤ r := by
    unfold r
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  let τ := fun t : Positions n w => σ t.1
  have hh (l : ℕ) (hl : l ∈ range T) (k i : Fin (b+1)) :=
    one_sender hb (by exact_mod_cast hn : (2:ℝ) ≤ n) hp (quadratic_cell hr hl)
      (by have := mem_range.mp hl; omega) τ k i (allocated_group n hw h k i)
  choose! m j hne hg he using hh
  refine ⟨m,from_grid τ m hg,?_⟩
  intro l hl k i
  refine ⟨j l k i,hne l hl k i,fun a =>
    mesh_flag_bound hp (quadratic_cell hr hl) _ _ _ _ (hne l hl k i),?_⟩
  rw [← position_sum n w (fun a => sweepFlag T l (σ a) k i (j l k i))]
  exact he l hl k i

end
end S7
