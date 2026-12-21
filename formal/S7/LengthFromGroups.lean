module

public import S7.BalancedCredit
public import S7.FiniteLength

/-! Section 5. Pass from the individual flag and group estimates to
the relative shortfall, using a single sparse design for all sweeps. -/
@[expose] public section
namespace S7
open Finset Equiv Real
noncomputable section

theorem sweep_orders {b : ℕ} (hb : 2 ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (σ : ι → Perm (Fin (b+1))) (w : ι → ℝ),
      Fintype.card ι ≤ (b+1)^3+1 ∧ (∀ a, 0 < w a) ∧ ∑ a, w a = 1 ∧
      BalancedOrders σ w := by
  obtain ⟨ι,hi,σ,w,hs,hp,hn,he⟩ := sparse_orders (show 2 ≤ b+1 by omega)
  exact ⟨ι,hi,σ,w,hs,hp,hn,fun k i j => by simpa using he k i j⟩

def groupCharge (n r : ℝ) (T k : ℕ) :=
  log r*√(n*log n/(r^3*T))+(1+log r+2*log ((T:ℝ)/((k:ℝ)+1)))*log n

theorem charge_bound {n r C : ℝ} {T k N : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (hc : 1 ≤ C) (hk : k ∈ range T) (hs : (N:ℝ) ≤ r^3+1) :
    r*N*(C*log r/(r^2*T))+r^2*(C*groupCharge n r T k) ≤
      (2*C)*sweepCharge n r T k := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T from
    lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp hk))
  have hp : 0 < r := by linarith
  have hl := log_pos (show 1 < r by linarith)
  have hn' := log_pos (show 1 < n by linarith)
  have hC : 0 < C := by linarith
  have h1 : (N:ℝ) ≤ 2*r^3 := by linarith [one_le_pow₀ (show 1 ≤ r by linarith) (n:=3)]
  have h2 : r*N*(C*log r/(r^2*T)) ≤ 2*C*(r^2*log r/T) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp.le)
      (by positivity)).trans_eq ?_
    field_simp
  have hg : 0 ≤ groupCharge n r T k := by
    have := log_nonneg ((one_le_div (by positivity : 0 < (k:ℝ)+1)).mpr
      (show (k:ℝ)+1 ≤ T by exact_mod_cast mem_range.mp hk))
    unfold groupCharge
    positivity
  change _ ≤ 2*C*(r^2*log r/T + r^2*groupCharge n r T k)
  linarith only [h2,show 0 ≤ C*r^2*groupCharge n r T k by positivity]

def sweepFlag {b : ℕ} (T l : ℕ) (σ : Perm (Fin (b+1))) (k i j : Fin (b+1)) :=
  flagLoss (quadLevel (b+1) T (↑(l+1:ℕ))) (quadLevel (b+1) T l) σ k i j

theorem length_from_groups {ι : Type} [Fintype ι] {b n : ℕ} {C : ℝ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hc : 1 ≤ C) {σ : ι → Perm (Fin (b+1))} {w : ι → ℝ}
    (hs : Fintype.card ι ≤ (b+1)^3+1) (hw : BalancedOrders σ w)
    (m : ℕ → Fin (b+1) → Fin (b+1) → ℕ)
    (h : let r := (b:ℝ)+1
         let T := sweepCount n r
         32 ≤ (n:ℝ)/(r^3*log n) → ∀ l ∈ range T, ∀ k i, ∃ j, j ≠ i ∧
          (∀ a, 0 ≤ sweepFlag T l (σ a) k i j ∧
            sweepFlag T l (σ a) k i j ≤ C*log r/(r^2*T)) ∧
          (∑ a, (⌊(n:ℝ)*w a⌋₊:ℝ) * sweepFlag T l (σ a) k i j) -
            (m l k i:ℝ)*log 2 ≤ C*groupCharge n r T l) :
    let r := (b:ℝ)+1
    let T := sweepCount n r
    n*rate r*(1-4096*C*(r^3*log n/n)^((2:ℝ)/5)) ≤
      (∑ l ∈ range T, ∑ k, ∑ i, (m l k i:ℝ)) ∧
      (32 ≤ (n:ℝ)/(r^3*log n) → 2 ≤ T ∧ r^2*T ≤ n) := by
  intro r T
  let M := fun l => ∑ k, ∑ i, m l k i
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 3 ≤ r := by
    unfold r
    have : (2:ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hs' : (Fintype.card ι:ℝ) ≤ r^3+1 := by unfold r; exact_mod_cast hs
  have he (l) : (M l:ℝ) = ∑ k, ∑ i, (m l k i:ℝ) := by simp [M]
  simp_rw [← he,show 4096*C = 2048*(2*C) by ring]
  apply uniform_from_sweeps hn' hb (by linarith) M
  intro _ _ hQ l hl
  choose j hj hd hm using h hQ l hl
  rw [he]
  exact (rounded_sweep hb hw (quadLevel r T (↑(l+1:ℕ))) (quadLevel r T l) n j hj (m l)
    (L:=C*log r/(r^2*T)) (fee:=C*groupCharge n r T l) (fun a k i => hd k i a) hm).trans
    (charge_bound hn' hr hc hl hs')

end
end S7
