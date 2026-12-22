module

public import S7.SiteProduct

/-! The local Kraus families for a single coherent message. Full and
tail outcomes are both included in the sender's completeness relation. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000

variable {ι ν X Y K B T : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    [Fintype X] [Fintype Y] [Fintype K] [Fintype B] [Fintype T] {r m : ℕ}

def packLabel (A : K → Wire X Y) : Wire X (K × Y) where
  toFun x := WithLp.toLp 2 fun z => A z.1 x z.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem pack_norm (A : K → Wire X Y) (x : Register X) :
    ‖packLabel A x‖^2 = ∑ k, ‖A k x‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rfl

abbrev Bank (ν : Type) := ν → Bit
abbrev GateBank (ν : Type) [Fintype ν] [DecidableEq ν] := Wire (Bank ν) (Bank ν)

def flagScale (ν : Type) [Fintype ν] [DecidableEq ν] :=
  (↑(√(Fintype.card (Bank ν):ℝ)) : ℂ)⁻¹

variable (i : ι) (a c : ν → ι → ℝ)

def uncorrected (w : Bank ν) : GateBank ν :=
  flagScale ν • (blockOp i a c w).toLinearMap

def sendGate (w : Bank ν) : GateBank ν :=
  (diagUnit (senderPhase i a c w)
    (fun z => by simp [senderPhase,norm_prod,phasor_unit,gate_unit])).toLinearEquiv.toLinearMap.comp
      (uncorrected i a c w)

def receiveGate (w : Bank ν) (L : Register (Bank ν) →L[ℂ] Register (Bank ν)) : GateBank ν :=
  (diagUnit (receiverPhase i a c w)
    (fun z => by simp [receiverPhase,norm_prod,gate_unit])).toLinearEquiv.toLinearMap.comp
      (CFC.sqrt L).toLinearMap

omit [DecidableEq ι] in
theorem send_norm (w : Bank ν) (x : Register (Bank ν)) :
    ‖sendGate i a c w x‖ = ‖uncorrected i a c w x‖ :=
  LinearIsometryEquiv.norm_map (diagUnit (senderPhase i a c w)
    (fun z => by simp [senderPhase,norm_prod,phasor_unit,gate_unit])) _

omit [DecidableEq ι] in
theorem receive_norm (w : K → Bank ν) (L : K → Register (Bank ν) →L[ℂ] Register (Bank ν))
    (hp : ∀ k, 0 ≤ L k) (hn : ∑ k, L k = 1) (x : Register (Bank ν)) :
    ‖packLabel (fun k => receiveGate i a c (w k) (L k)) x‖ = ‖x‖ := by
  have he (k : K) : ‖receiveGate i a c (w k) (L k) x‖ = ‖CFC.sqrt (L k) x‖ :=
    LinearIsometryEquiv.norm_map (diagUnit (receiverPhase i a c (w k))
      (fun z => by simp [receiverPhase,norm_prod,gate_unit])) _
  have hs (k : K) : ‖CFC.sqrt (L k) x‖^2 = vectorState x (L k) := by
    rw [← vector_norm, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (L k))).star_eq,
      CFC.sqrt_mul_sqrt_self _ (hp k)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm]
  simp_rw [he,hs,← map_sum,hn,vector_one]

variable [DecidableEq K]

def atLabel (k : K) (A : Wire X Y) (l : K) : Wire X Y := if l = k then A else 0

theorem at_label_norm (k : K) (A : Wire X Y) (x : Register X) :
    ‖packLabel (atLabel k A) x‖^2 = ‖A x‖^2 := by
  rw [pack_norm,sum_eq_single k]
  · simp [atLabel]
  · intro l _ hl; simp [atLabel,hl]
  simp

def senderBranches (e : ((B × K) ⊕ T) ≃ Bank ν) (k : K) :
    B ⊕ T → K → GateBank ν :=
  Sum.elim (fun b l => sendGate i a c (e (.inl (b,l))))
    (fun t => atLabel k (uncorrected i a c (e (.inr t))))

def decoderBranches (e : ((B × K) ⊕ T) ≃ Bank ν) (k : K)
    (L : B → Fin r → K → Register (Bank ν) →L[ℂ] Register (Bank ν)) :
    B ⊕ T → Fin r → K → GateBank ν :=
  Sum.elim (fun b j l => receiveGate i a c (e (.inl (b,l))) (L b j l))
    (fun _ _ => atLabel k LinearMap.id)

omit [DecidableEq ι] in
theorem sender_complete (h : ∀ t, WeakMove i (a t) (c t)) (e : ((B × K) ⊕ T) ≃ Bank ν)
    (k : K) : InstrumentNorm (fun z => packLabel (senderBranches i a c e k z)) := by
  intro x
  have hn : ∑ w, ‖uncorrected i a c w x‖^2 = ‖x‖^2 := by
    have h1 := word_norm_all h x
    change (∑ w, ‖flagScale ν • blockOp i a c w x‖^2) = _
    simp only [norm_smul,mul_pow,← mul_sum,h1]
    unfold flagScale Bank
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),inv_pow,
      sq_sqrt (by positivity),inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_pos.ne')]
  rw [← hn,← e.sum_comp (fun w => ‖uncorrected i a c w x‖^2),
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    simp only [senderBranches, Sum.elim_inl, pack_norm,send_norm]
  exact sum_congr rfl fun t _ => at_label_norm k _ _

omit [DecidableEq ι] [Fintype B] [Fintype T] in
theorem decoder_isometric (e : ((B × K) ⊕ T) ≃ Bank ν) (k : K)
    (L : B → Fin r → K → Register (Bank ν) →L[ℂ] Register (Bank ν))
    (hp : ∀ b j l, 0 ≤ L b j l) (hn : ∀ b j, ∑ l, L b j l = 1)
    (z : B ⊕ T) (j : Fin r) (x : Register (Bank ν)) :
    ‖packLabel (decoderBranches i a c e k L z j) x‖ = ‖x‖ := by
  cases z with
  | inl b => exact receive_norm i a c (fun l => e (.inl (b,l))) (L b j) (hp b j) (hn b j) x
  | inr t =>
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact at_label_norm k LinearMap.id x

end
end S7
