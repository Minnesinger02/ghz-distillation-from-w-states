module

public import S7.Senders

/-! Serial composition over physical senders, positions and grid levels.
Both the bit counts and the number of public messages are integral. -/
@[expose] public section
namespace S7
open Finset Real Equiv
noncomputable section

variable {ν : Type} [Fintype ν] [DecidableEq ν] {b n : ℕ}
    {x y ε : ℝ} {T : ℕ}

theorem fin_segments {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ}
    (v : ℕ → ν → ι → ℝ) (m : Fin n → ℕ)
    (h : ∀ i : Fin n, Segment (v i.val) (v (i.val+1)) r d (m i) ε) :
    Segment (v 0) (v n) r (n*d) (∑ i, m i) (n*ε) := by
  let g := fun i => if h : i < n then m ⟨i,h⟩ else 0
  have he : ∑ i, m i = ∑ t ∈ range n, g t := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => by simp [g,i.isLt]
  rw [he]
  exact forward_segments _ _ _ _ _ fun t ht => by
    simpa [g,mem_range.mp ht] using h ⟨t,mem_range.mp ht⟩

theorem from_position (σ : ν → Perm (Fin (b+1))) (k : Fin (b+1)) (m : Fin (b+1) → ℕ)
    (h : ∀ i : Fin (b+1), Segment (fun t => inPosition x y k i.val (σ t))
      (fun t => inPosition x y k (i.val+1) (σ t)) b 1 (m i) ε) :
    Segment (fun t => profile x y k.val (σ t)) (fun t => profile x y (k.val+1) (σ t))
      b (b+1) (∑ i, m i) (((b+1:ℕ):ℝ)*ε) := by
  have hh := fin_segments (fun s t => inPosition x y k s (σ t)) m h
  simpa only [inPosition,Nat.not_lt_zero,ite_false,Fin.isLt,ite_true,mul_one] using hh

theorem from_sweep (σ : ν → Perm (Fin (b+1))) (m : Fin (b+1) → Fin (b+1) → ℕ)
    (h : ∀ k (i : Fin (b+1)), Segment (fun t => inPosition x y k i.val (σ t))
      (fun t => inPosition x y k (i.val+1) (σ t)) b 1 (m k i) ε) :
    Segment (fun _ : ν => fun _ : Fin (b+1) => x) (fun _ => fun _ => y)
      b ((b+1)^2) (∑ k, ∑ i, m k i) ((((b+1:ℕ)^2:ℕ):ℝ)*ε) := by
  have hh := fin_segments (fun s t => profile x y s (σ t)) (fun k => ∑ i, m k i)
    (fun k => from_position σ k (m k) (h k))
  have h0 : (fun t => profile x y 0 (σ t)) = (fun _ : ν => fun _ : Fin (b+1) => x) := by
    funext t j; simp [profile]
  have h1 : (fun t => profile x y (b+1) (σ t)) = (fun _ : ν => fun _ : Fin (b+1) => y) := by
    funext t j; exact ite_eq_left ((σ t).symm j).isLt
  rw [h0,h1] at hh
  simpa only [sq,Nat.cast_mul,mul_assoc] using hh

def uniformCopies (ν : Type) (b T l : ℕ) :=
  fun _ : ν => fun _ : Fin (b+1) => quadLevel ((b:ℝ)+1) T l

theorem from_grid (σ : ν → Perm (Fin (b+1))) (m : ℕ → Fin (b+1) → Fin (b+1) → ℕ)
    (h : ∀ l ∈ range T, ∀ k (i : Fin (b+1)), Segment
      (fun t => inPosition (quadLevel (b+1) T (↑(l+1:ℕ))) (quadLevel (b+1) T l) k i.val (σ t))
      (fun t => inPosition (quadLevel (b+1) T (↑(l+1:ℕ))) (quadLevel (b+1) T l) k (i.val+1) (σ t))
      b 1 (m l k i) ε) :
    Segment (uniformCopies ν b T T) (uniformCopies ν b T 0)
      b (T*(b+1)^2) (∑ l ∈ range T, ∑ k, ∑ i, m l k i)
      (((T*(b+1)^2:ℕ):ℝ)*ε) := by
  rw [Nat.cast_mul,mul_assoc]
  exact reverse_segments (uniformCopies ν b T) _ _ _ _
    (fun l hl => from_sweep σ (m l) (h l hl))

end
end S7
