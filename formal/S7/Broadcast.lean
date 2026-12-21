module

public import S7.BinsDistance
public import S7.ScheduleCode

/-! The broadcast includes empty remainders without adding an error term.
A correction is evaluated separately at each party's decoded word.
The equal-label equation is imposed only on the original word ensemble. -/
@[expose] public section
namespace S7
open Finset Real InnerProductSpace
noncomputable section

variable {H E W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n m r M : ℕ}

def onReceivers : {r : ℕ} → (Fin r → H ≃ₗᵢ[ℂ] H) → (H ≃ₗᵢ[ℂ] H)
  | 0, _ => LinearIsometryEquiv.refl _ _
  | _+1, U => (U 0).trans (onReceivers fun j => U j.succ)

structure Controls (W H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : ℕ) where
  send : W → H ≃ₗᵢ[ℂ] H
  receive : Fin r → W → H ≃ₗᵢ[ℂ] H

def correct (C : Controls W H r) (w : W) (out : Fin r → W) :=
  (C.send w).trans (onReceivers fun j => C.receive j (out j))

theorem extend_bins {B K : Type} [Fintype B] [Fintype K] [Fintype W]
    (u : B × K ↪ W) {t : ℕ} (ht : Fintype.card B*Fintype.card K + t = Fintype.card W) :
    ∃ e : (B × K ⊕ Fin t) ≃ W, ∀ b k, e (.inl (b,k)) = u (b,k) := by
  classical
  let s := Set.range u
  let a : (B × K) ≃ s := Equiv.ofInjective u u.injective
  have h := Fintype.card_congr (Equiv.Set.sumCompl s)
  rw [Fintype.card_sum,← Fintype.card_congr a,Fintype.card_prod,← ht] at h
  let c : Fin t ≃ (sᶜ : Set W) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact (Nat.add_left_cancel h).symm)
  exact ⟨(a.sumCongr c).trans (Equiv.Set.sumCompl s),fun _ _ => rfl⟩

variable [CompleteSpace H] [FiniteDimensional ℂ H] [CompleteSpace E]
    [Fintype W] [Nonempty W] {F : Fin r → Flags W E n m}

abbrev Transcript (W : Type) [Fintype W] (M : ℕ) :=
  Fin (Fintype.card W / M) ⊕ Fin (Fintype.card W % M)

abbrev Broadcast (W H : Type) [Fintype W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (r M : ℕ) :=
  Channel (Transcript W M) (BlocksOf W H) (Recovered (Fin M) r H)

/-- A certificate keeps the public partition, decoder effects and the
exact channel equality. Controls do not have access to other labels. -/
def UsesBins (I : JointInput F (H →L[ℂ] H)) (C : Controls W H r) (A : Broadcast W H r M) :=
  let L := Fintype.card W
  ∃ (u : Fin (L/M) × Fin M ↪ W) (e : (Fin (L/M) × Fin M ⊕ Fin (L%M)) ≃ W)
    (_ : ∀ b k, e (.inl (b,k)) = u (b,k)) (k : Fin M)
    (Λ : Fin (L/M) → Fin r → Fin M → (E →L[ℂ] E))
    (hp : ∀ b j k, 0 ≤ Λ b j k) (hn : ∀ b j, ∑ k, Λ b j k = 1),
    A = binChannel e (fun b i => decodeBlock I (Λ b)
      (fun o => correct C (u (b,i)) (fun j => u (b,o j))) (hp b) (hn b))
      ((slot (BlocksOf (Fin r → Fin M) H) k).comp (slot H (fun _ : Fin r => k)))

theorem broadcast_close {I : JointInput F (H →L[ℂ] H)}
    (x : W → H) (φ : H) (C : Controls W H r)
    (hv : ∀ w, I.ρ w = vectorState (x w))
    (hc : ∀ w, correct C w (fun _ => w) (x w) = φ) (hm : 0 < M)
    {ε : ℝ} (h : HasCode I M ε) :
    ∃ A : Broadcast W H r M, UsesBins I C A ∧ Close (vectorState (flagged x) ∘ pull A)
      (vectorState (recoveredTarget (Fin M) r φ)) ε := by
  have hx (w) : ‖x w‖ = 1 := by
    have hh := I.norm w
    rw [hv,vector_one] at hh
    nlinarith [norm_nonneg (x w)]
  have hφ : ‖φ‖ = 1 := by
    obtain ⟨w⟩ : Nonempty W := inferInstance
    rw [← hc w,LinearIsometryEquiv.norm_map,hx]
  let L := Fintype.card W
  let K := Fin M
  let B := Fin (L/M)
  let : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hm
  obtain ⟨u,Λ,hp,hn,_,he⟩ := h
  obtain ⟨e,hu⟩ := extend_bins u (t := L%M) (by
    rw [Fintype.card_fin,Fintype.card_fin,mul_comm,add_comm]
    exact Nat.mod_add_div L M)
  let U (b : B) (k : K) (o : Fin r → K) :=
    correct C (u (b,k)) (fun j => u (b,o j))
  let D (b : B) (k : K) := decodeBlock I (Λ b) (U b k) (hp b) (hn b)
  let k : K := ⟨0,hm⟩
  let R := (slot (BlocksOf (Fin r → K) H) k).comp (slot H (fun _ : Fin r => k))
  let y := recoveredTarget (Fin M) r φ
  have hd (b : B) : ‖fullVector e D x b-y‖ = coherentError I (Λ b) (fun k => u (b,k)) := by
    unfold fullVector
    simp only [hu]
    exact label_distance I (fun k => u (b,k)) (Λ b) (fun k => x (u (b,k))) φ (U b)
      (hp b) (hn b) (fun k => hv _) (fun k => hc _)
  have hb := bins_close e D R x y hx (recovered_unit r hφ)
  simp only [hd,Fintype.card_fin] at hb
  exact ⟨binChannel e D R,⟨u,e,hu,k,Λ,hp,hn,rfl⟩,fun T h0 h1 => (hb T h0 h1).trans he⟩

end
end S7
