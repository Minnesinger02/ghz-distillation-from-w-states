module

public import S7.ExecuteOutput
public import S7.UnequalProtocol
public import S7.OrbitProtocol

/-! End-to-end reliable lower and upper bounds. Lower protocols and the
converse use precisely the same input, target, distance, and local syntax. -/
@[expose] public section
namespace S7
open Finset Real Filter Topology Equiv
noncomputable section

theorem lower_of_strict {S : Set ℝ} {R : ℝ} (hb : BddAbove S)
    (hn : ∀ x ∈ S, 0 ≤ x) (h : ∀ x : ℝ, 0 ≤ x → x < R → x ∈ S) :
    R ≤ sSup S := by
  by_contra! hl
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  have hs := Real.sSup_nonneg hn
  exact hx.not_ge (le_csSup hb (h x (hs.trans hx.le) hx'))

theorem reliable_protocol (p : ℕ) (hp : 3 ≤ p) {R : ℝ} (hR : 0 ≤ R) (hu : R < rate p) :
    ∃ (k : ℕ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, GHZProtocol (inputW p n) k ⌊(n:ℝ)*R⌋₊ (e n) := by
  let : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨k,e,he,h⟩ := reliable_distillation hp hR hu
  refine ⟨k,e,he,h.mono fun n hn => ?_⟩
  obtain ⟨m,c,ht,hd⟩ := hn
  exact output_protocol (exact_output hd ht)

theorem reliable_rate_interval {p : ℕ} (hp : 3 ≤ p) :
    rate p ≤ Distillable (initial p) ∧ Distillable (initial p) ≤ cap p := by
  refine ⟨lower_of_strict ⟨cap p,fun _ h => locc_ceiling hp h⟩
    (fun _ h => h.1) ?_,locc_sup_ceiling hp⟩
  intro R hR hu
  obtain ⟨k,e,he,h⟩ := reliable_protocol p hp hR hu
  exact ⟨hR,e,he,h.mono (fun _ hn => ⟨k,hn⟩)⟩

/-- The tripartite interval in bits. Both endpoints refer to the same
supremum over finite trace-preserving protocols. -/
theorem tripartite_interval :
    3/4 * bits (1/3) ≤ Distillable (initial 3) ∧
    Distillable (initial 3) ≤ log 3 / (2*log 2) := by
  have h := reliable_rate_interval (p:=3) (by decide)
  rw [three_party_ceiling] at h
  norm_num [rate,tripartiteUpper] at h ⊢
  exact h

theorem unequal_reliable {b : ℕ} (hb : 2 ≤ b) {a : Fin (b+1) → ℝ}
    (ha : Valid univ a) {R : ℝ} (hR : 0 ≤ R) (hu : R < sepVal univ a) :
    LOCCRate a R := by
  obtain ⟨k,e,he,h⟩ := unequal_distillation hb ha hR hu
  refine ⟨hR,e,he,h.mono fun n hn => ?_⟩
  obtain ⟨m,c,ht,hd⟩ := hn
  exact ⟨k,output_protocol (exact_output hd ht)⟩

theorem orbit_reliable {b : ℕ} (hb : 0 < b) {a : Fin (b+1) → ℝ}
    (ha : Valid univ a) {R : ℝ} (hR : 0 ≤ R)
    (hu : R * log 2 < (Fintype.card (Perm (Fin (b+1))):ℝ) * potential univ a) :
    ReliableRate (permute a) R := by
  obtain ⟨c,k,e,he,h⟩ := orbit_distillation hb ha hu
  refine ⟨hR,e,he,h.mono fun n hn => ?_⟩
  obtain ⟨m,ht,hd⟩ := hn
  exact ⟨k,output_protocol (exact_output hd ht)⟩

theorem finite_length_protocol {b : ℕ} (hb : 2 ≤ b) {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ k m : ℕ, GHZProtocol (inputW (b+1) n) k m ((n:ℝ)^(-c)) ∧
      (k:ℝ) ≤ ((b:ℝ)+1)^2*((n:ℝ)/log n)^((1:ℝ)/5) ∧
      (n:ℝ)*rate ((b:ℝ)+1) - m ≤ A*(n:ℝ)^((3:ℝ)/5)*(log n)^((2:ℝ)/5) := by
  obtain ⟨A,hA,h⟩ := fixed_length_output hb hc
  refine ⟨A,hA,fun n hn => ?_⟩
  obtain ⟨k,m,hk,hm,he⟩ := h n hn
  exact ⟨k,m,full_protocol hk,hm,he⟩

theorem growing_length_protocol {c : ℝ} (hc : 0 < c) (b : ℕ → ℕ)
    (hb : ∀ᶠ n in atTop, 2 ≤ b n)
    (hg : Tendsto (fun n => ((b n:ℝ)+1)^3 * log n / n) atTop (𝓝 0)) :
    ∃ k m : ℕ → ℕ, (∀ᶠ n in atTop, GHZProtocol (inputW (b n+1) n) (k n) (m n) ((n:ℝ)^(-c))) ∧
      Tendsto (fun n => deficitFraction n (b n) (m n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(-c)) atTop (𝓝 0) := by
  obtain ⟨k,m,hs,hd,he⟩ := growing_length_output hc b hb hg
  exact ⟨k,m,hs.mono (fun _ h => full_protocol h),hd,he⟩

end
end S7
