module

public import S7.FlagPreparation
public import S7.LetterGates
public import S7.UnitarySites

/-! All local Kraus matrices for joint recovery, without conditioning on
correct decoding. A wrong label controls a local gate as well. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {i : ι} {r : ℕ} {R : Receivers i r} (A : ν → Letter R)

variable (P : ∀ t, Preparation (A t)) {M : ℕ}

def wordSender (w : Alphabet A) : Gate (Cell A) := mixedUnit (fun t => (A t).send (w t))

def wordReceiver (j : Fin r) (w : Alphabet A) : Gate (Cell A) :=
  mixedUnit (fun t => (A t).recv j (w t))

theorem word_leftover (w : Alphabet A) (k l : Fin M) (o : Fin r → Fin M)
    (x : ι → Register (Cell A)) (z : ι → Cell A) :
    (slot (BlocksOf (Fin r → Fin M) (Residual A)) k).comp
      (slot (Residual A) (fun _ : Fin r => k)) (prepareFlags A P (tensorKet x) w) l o z =
    atLabel k ((flagRows A P).K w).toLinearMap l (x i) (z i) *
      ∏ j, atLabel k (LinearMap.id : Wire (Cell A) (Cell A)) (o j) (x (R.sites j))
        (z (R.sites j)) := by
  change (PiLp.single 2 k (PiLp.single 2 (fun _ : Fin r => k)
    (atSite i ((flagRows A P).K w) (tensorKet x))) :
    Recovered (Fin M) r (Residual A)) l o z = _
  rw [PiLp.single_apply,site_tensor]
  by_cases hl : l = k
  · subst l
    by_cases ho : o = fun _ => k
    · subst o
      simp only [ite_true,atLabel,LinearMap.id_apply,PiLp.single_apply]
      change (∏ j, Function.update x i ((flagRows A P).K w (x i)) j (z j)) = _
      rw [product_roles R,Function.update_self]
      congr 1
      exact prod_congr rfl fun j _ => by rw [Function.update_of_ne (R.other j)]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ho
    rw [prod_eq_zero (mem_univ j) (by simp [atLabel,show o j ≠ k from hj])]
    simp [ho]
  simp [hl,atLabel]

abbrev WordChannel (M : ℕ) :=
  Channel (Transcript (Alphabet A) M) (Residual A) (Recovered (Fin M) r (Residual A))

def LocalWord (B : WordChannel A M) :=
  ∃ L : Transcript (Alphabet A) M → ι → Fin M → Wire (Cell A) (Cell A),
    OneMessage i (fun z j => packLabel (L z j)) ∧
    ∀ z (p : ι → Fin M) (x : ι → Register (Cell A)),
    B.K z (tensorKet x) (p i) (fun j => p (R.sites j)) = tensorKet (fun j => L z j (p j) (x j))

theorem bins_local {B : Broadcast (Alphabet A) (Residual A) r M}
    (h : UsesBins (letterInput A) (letterControls A) B) :
    LocalWord A (afterEmbedding (prepareFlags A P) B) := by
  obtain ⟨u,e,hu,k,L,hp,hn,rfl⟩ := h
  let U := announced (flagRows A P) (wordSender A) e k
  let V := decoded (wordReceiver A) e k L
  let H := fun z => (labelOwners R _).symm (U z,V z)
  have hU (z) : H z i = U z :=
    congrArg Prod.fst ((labelOwners R _).apply_symm_apply (U z,V z))
  have hV (z j) : H z (R.sites j) = V z j :=
    congrFun (congrArg Prod.snd ((labelOwners R _).apply_symm_apply (U z,V z))) j
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · simp_rw [hU]
    exact announced_complete _ _ _ _
  · intro z j hj x
    obtain ⟨l,rfl⟩ := R.all j hj
    dsimp only
    rw [hV]
    exact decoded_isometry _ _ _ _ hp hn z l x
  intro z p x
  ext s
  change _ = ∏ j, H z j (p j) (x j) (s j)
  rw [product_roles R,hU]
  simp_rw [hV]
  cases z with
  | inl b =>
    let v := fun j => u (b,j)
    let o := fun j => p (R.sites j)
    change decodeBlock (letterInput A) (L b)
      (fun out => correct (letterControls A) (v (p i)) (fun j => v (out j))) (hp b) (hn b)
      (prepareFlags A P (tensorKet x) (e (.inl (b,p i)))) o s =
      afterUnit (wordSender A (e (.inl (b,p i)))) ((flagRows A P).K (e (.inl (b,p i))))
        (x i) (s i) *
        ∏ j, afterUnit (wordReceiver A j (e (.inl (b,o j)))) (CFC.sqrt (L b j (o j)))
          (x (R.sites j)) (s (R.sites j))
    simp_rw [hu]
    exact corrected_product R ((flagRows A P).K (v (p i))) (fun j => CFC.sqrt (L b j (o j)))
      (wordSender A (v (p i))) (fun j => wordReceiver A j (v (o j))) x s
  | inr t => exact word_leftover A P (e (.inr t)) k (p i) (fun j => p (R.sites j)) x s

end
end S7
