module

public import S7.CircuitPlan
public import S7.Operational
public import S7.LengthLimits

/-! Readout is a product of independent local partial traces. Both the fixed
and growing length constructions now use the same GHZProtocol predicate. -/
@[expose] public section
namespace S7
open Finset
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

variable {ι ν U Z G : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  [Fintype U] [DecidableEq U] [Fintype Z] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [FiniteDimensional ℂ G] {k r m l t n : ℕ} {ε : ℝ}

def splitOutput (ν : Type) (h : t+l=m) :
    (Digit m × Bank ν) ≃ (Bank ν × Digit l) × Digit t where
  toFun a := ((a.2,((digitPair h).symm a.1).2),((digitPair h).symm a.1).1)
  invFun a := (digitPair h (a.2,a.1.2),a.1.1)
  left_inv a := by simp
  right_inv a := by simp

def readSite (h : t+l=m) (p : Bank ν × Digit l) : Wire (Digit m × Bank ν) (Digit t) where
  toFun x := sliceWire (splitOutput ν h) x p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem end_local (h : t+l=m) : LocalPlan ι 0
    (fun (z : Unused ι ν l) i => readSite h (z.1 i,z.2 i)) := by
  let e := joinColumns (ι:=ι) (Equiv.refl (Bank ν × Digit l))
  refine .privateEnd e (fun _ => readSite h) ?_ (fun _ _ => rfl)
  intro _ x
  rw [PiLp.norm_sq_eq_of_L2 _ x, ← (splitOutput ν h).symm.sum_comp (fun z => ‖x z‖^2),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
  rfl

theorem execute_readout {D : Channel Z (DataSpace ι ν) G} {S : Readout ι ν m G}
    (hD : Wired ι ν r k m D S) (h : t+l=m) :
    Executes k (serial D (readChannel S h)) := by
  obtain ⟨L,hL,he⟩ := circuit_local hD
  let A := fun (z : Z × Unused ι ν l) (i : ι) =>
    (readSite h (z.2.1 i,z.2.2 i)).comp (packLabel (L z.1 i))
  refine ⟨A,.serially hL (end_local h) (fun _ _ _ => rfl),?_⟩
  intro z x
  ext o
  change S.part (joinColumns (digitPair h) (o,z.2.2)) (D.K z.1 (tensorKet x)) z.2.1 = _
  rw [he]
  rfl

theorem output_protocol {x : DataSpace ι ν} (h : Produces x r k t ε) :
    GHZProtocol x k t ε := by
  obtain ⟨ρ,⟨m,l,he,Z,G,_,_,_,_,_,D,S,hS,rfl⟩,hh⟩ := h
  refine ⟨_,_,_,_,execute_readout hS he,?_,hh⟩
  rw [channel_trace,trace_pure]

theorem fitted_protocol {x : DataSpace ι (Fin n)} (h : Fitted U x r k t ε) :
    GHZProtocol x k t ε := by
  obtain ⟨e,ρ,⟨m,l,he,Z,G,_,_,_,_,_,D,S,hS,hr⟩,hh⟩ := h
  have hk := executes_serial (supply_executes (ι:=ι) e) (execute_readout hS he)
  rw [zero_add] at hk
  exact ⟨_,_,_,ρ,hk,hr,hh⟩

theorem full_protocol {b : ℕ} (h : FullOutput b n k t ε) :
    GHZProtocol (inputW (b+1) n) k t ε := by
  obtain ⟨U,_,_,hh⟩ := h
  exact fitted_protocol hh

end
end S7
