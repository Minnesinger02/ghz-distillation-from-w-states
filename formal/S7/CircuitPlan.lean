module

public import S7.SelectedPlan

/-! Finite LOCC implementation of all rounds. Previously produced digits
are carried through the next operation without ever being copied or read. -/
@[expose] public section
namespace S7
open Finset
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

variable {ι ν Z W G : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype Z] [Fintype W] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [FiniteDimensional ℂ G] {k r m l : ℕ} {i : ι}

def PackedRun (k : ℕ) (D : Channel Z (DataSpace ι ν) G) (S : Readout ι ν m G) :=
  ∃ L : Z → ι → Digit m → GateBank ν, LocalPlan ι k (fun z j => packLabel (L z j)) ∧
    ∀ (z : Z) (p : Stripe ι m) (x : ι → Register (Bank ν)),
    S.part p (D.K z (tensorKet x)) = tensorKet (fun j => L z j (p j) (x j))

def twoDigits (m l : ℕ) (ν : Type) :
    (Digit (m+l) × Bank ν) ≃ Digit m × (Digit l × Bank ν) where
  toFun z := (((digitPair (rfl : m+l=m+l)).symm z.1).1,
    ((digitPair (rfl : m+l=m+l)).symm z.1).2,z.2)
  invFun z := (digitPair rfl (z.1,z.2.1),z.2.2)
  left_inv z := by simp
  right_inv z := by simp

def carried (m : ℕ) (L : Digit l → GateBank ν) :
    Wire (Digit m × Bank ν) (Digit (m+l) × Bank ν) where
  toFun x := WithLp.toLp 2 (fun z => packLabel L
    (sliceWire (Equiv.refl _) x ((twoDigits m l ν) z).1) ((twoDigits m l ν) z).2)
  map_add' x y := by
    ext z
    have he (p : Digit m) : sliceWire (Equiv.refl _) (x+y) p =
        sliceWire (Equiv.refl _) x p + sliceWire (Equiv.refl _) y p := rfl
    simp [he]
  map_smul' c x := by
    ext z
    have he (p : Digit m) : sliceWire (Equiv.refl _) (c • x) p =
        c • sliceWire (Equiv.refl _) x p := rfl
    simp [he]

def appendGates (A : Digit m → GateBank ν) (B : Digit l → GateBank ν)
    (u : Digit (m+l)) : GateBank ν :=
  let pq := (digitPair (rfl : m+l=m+l)).symm u
  (B pq.2).comp (A pq.1)

omit [FiniteDimensional ℂ G] in
theorem packed_prepend {R : Receivers i r}
    {A : Channel W (DataSpace ι ν) (Labels r m (DataSpace ι ν))}
    {D : Channel Z (DataSpace ι ν) G} {S : Readout ι ν l G}
    (ha : PackedStep R A) (hd : PackedRun k D S) :
    PackedRun (k+1) (serial A (keep r m D)) (nextReadout R m S) := by
  obtain ⟨U,hU,hu⟩ := ha
  obtain ⟨V,hV,hv⟩ := hd
  let L := fun (z : W × Z) j => appendGates (U z.1 j) (V z.2 j)
  have hl : LocalPlan ι k (fun z j => carried m (V z j)) := by
    refine .carry (Equiv.refl _) (twoDigits m l ν) hV ?_
    intro z j x p y
    let e := twoDigits m l ν
    change packLabel (V z j) (sliceWire (Equiv.refl _) x (e (e.symm (p,y))).1)
      (e (e.symm (p,y))).2 = _
    rw [Equiv.apply_symm_apply]
  refine ⟨L,?_,?_⟩
  · rw [Nat.add_comm k 1]
    exact .serially hU hl (fun _ _ _ => rfl)
  intro z o x
  let e := joinColumns (ι:=ι) (digitPair (rfl : m+l=m+l))
  let p := (e.symm o).1
  let q := (e.symm o).2
  change S.part q (D.K z.2 (A.K z.1 (tensorKet x) (p i) (fun j => p (R.sites j)))) = _
  rw [hu,hv]
  rfl

theorem circuit_local {D : Channel Z (DataSpace ι ν) G} {S : Readout ι ν m G}
    (h : Wired ι ν r k m D S) : PackedRun k D S := by
  induction h with
  | empty =>
    refine ⟨fun _ _ _ => LinearMap.id, .isometry ?_, fun _ _ _ => rfl⟩
    intro _ x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm]
    simp [Digit]
  | whole ha _ ih => exact packed_prepend (packed_whole ha) ih
  | subset e ha _ ih => exact packed_prepend (packed_part e ha) ih

end
end S7
