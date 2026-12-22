module

public import S7.RoundExecution
public import S7.Supply

/-! Partitioning the copies consists of the same permutation at each site.
Inactive copies are either kept coherently, or locally discarded at input. -/
@[expose] public section
namespace S7
open Finset
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 860000

variable {ι ν U V Z : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype Z] {r m : ℕ} {i : ι}

def bankSplit (e : (U ⊕ V) ≃ ν) : Bank ν ≃ Bank V × Bank U where
  toFun z := (fun t => z (e (.inr t)), fun t => z (e (.inl t)))
  invFun p t := Sum.elim p.2 p.1 (e.symm t)
  left_inv z := by
    funext t
    obtain ⟨u,rfl⟩ := e.surjective t
    cases u <;> simp
  right_inv z := by simp

def bankSlice (e : (U ⊕ V) ≃ ν) (v : Bank V) : Wire (Bank ν) (Bank U) where
  toFun x := sliceWire (bankSplit e) x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supply_executes (e : (U ⊕ V) ≃ ν) : Executes 0 (supply ι e) := by
  refine ⟨fun z i => bankSlice e (z i),
    .privateEnd (Equiv.refl _) (fun _ => bankSlice e) ?_ (fun _ _ => rfl),fun z x => rfl⟩
  intro _ x
  rw [PiLp.norm_sq_eq_of_L2 _ x,← (bankSplit e).symm.sum_comp (fun z => ‖x z‖^2),
    Fintype.sum_prod_type]
  simp only [PiLp.norm_sq_eq_of_L2]
  rfl

def withInactive (e : (U ⊕ V) ≃ ν) (A : GateBank U) : GateBank ν where
  toFun x := WithLp.toLp 2 (fun s =>
    A (bankSlice e ((bankSplit e s).1) x) ((bankSplit e s).2))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def bankOutput (e : (U ⊕ V) ≃ ν) (m : ℕ) :
    Digit m × Bank ν ≃ Bank V × (Digit m × Bank U) where
  toFun z := ((bankSplit e z.2).1,z.1,(bankSplit e z.2).2)
  invFun z := (z.2.1,(bankSplit e).symm (z.1,z.2.2))
  left_inv z := by simp
  right_inv z := by simp

def PackedStep (R : Receivers i r)
    (A : Channel Z (DataSpace ι ν) (Labels r m (DataSpace ι ν))) :=
  ∃ L : Z → ι → Digit m → GateBank ν, LocalPlan ι 1 (fun z j => packLabel (L z j)) ∧
    ∀ (z : Z) (p : Stripe ι m) (x : ι → Register (Bank ν)),
    A.K z (tensorKet x) (p i) (fun j => p (R.sites j)) =
      tensorKet (fun j => L z j (p j) (x j))

theorem packed_whole {R : Receivers i r} {A : RoundMap ι ν r m} (h : Placed R A) :
    PackedStep R A := by
  obtain ⟨L,hL,he⟩ := placed_action h
  exact ⟨L,.send hL,he⟩

theorem packed_part {R : Receivers i r} {A : RoundMap ι U r m} (e : (U ⊕ V) ≃ ν)
    (h : Placed R A) : PackedStep R (someRound e A) := by
  obtain ⟨L,hL,he⟩ := placed_action h
  let B := fun (z : Messages U m × Unit) j k => withInactive e (L z.1 j k)
  have hL' : LocalPlan ι 1 (fun z j => packLabel (fun k => withInactive e (L z j k))) := by
    refine .carry (bankSplit e) (bankOutput e m) (.send hL) ?_
    intro z j x v o
    change L z j o.1 (bankSlice e ((bankSplit e ((bankSplit e).symm (v,o.2))).1) x)
        (bankSplit e ((bankSplit e).symm (v,o.2))).2 = L z j o.1 (bankSlice e v x) o.2
    rw [Equiv.apply_symm_apply]
  have hunit : LocalPlan ι 0 (fun (_ : Unit) (_ : ι) =>
      (LinearMap.id : Wire (Digit m × Bank ν) (Digit m × Bank ν))) :=
    .isometry (fun _ _ => rfl)
  refine ⟨B,.serially hL' hunit (fun _ _ _ => rfl),?_⟩
  intro z p x
  ext s
  let v := fun j => (bankSplit e (s j)).1
  let u := fun j => (bankSplit e (s j)).2
  let x' := fun j => bankSlice e (v j) (x j)
  change A.K z.1 (tensorKet x') (p i) (fun j => p (R.sites j)) u =
    tensorKet (fun j => L z.1 j (p j) (x' j)) u
  rw [he]

end
end S7
