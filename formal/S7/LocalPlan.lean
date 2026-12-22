module

public import S7.ProductMap
public import S7.Wiring

/-! Finite public communication with no supplied ancillary entanglement.
Local quantum registers may change size. The local Kraus matrices are
multiplied along a path. The global input may be arbitrary. -/
@[expose] public section
namespace S7
open Finset
noncomputable section

variable {ι X Y Z W T U V P : Type} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype T]
    [Fintype U] [Fintype V] [Fintype P]

def InstrumentNorm (A : Z → Wire X Y) : Prop := ∀ x, ∑ z, ‖A z x‖^2 = ‖x‖^2

/-- One site measures. Other sites perform isometries chosen from the
public outcome. The outcome at this node is a single broadcast. -/
def OneMessage (i : ι) (A : Z → ι → Wire X Y) : Prop :=
  InstrumentNorm (fun z => A z i) ∧ ∀ z j, j ≠ i → ∀ x, ‖A z j x‖ = ‖x‖

def sliceWire (e : U ≃ P × X) (x : Register U) (p : P) : Register X :=
  WithLp.toLp 2 fun u => x (e.symm (p,u))

/-- Exact matrix equalities are part of the syntax. In particular carry
uses the same outcome for every coherent value of the retained register.
The adapt rule permits the entire continuation to depend on the public
outcome, with private disposal only at leaves. The independent serial
rule never reveals a private outcome to the next operation. -/
inductive LocalPlan (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z], ℕ → (Z → ι → Wire X Y) → Prop where
  | privateEnd {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
      (e : Z ≃ (ι → J)) (A : ι → J → Wire X Y) (hn : ∀ i, InstrumentNorm (A i))
      {B : Z → ι → Wire X Y} (he : ∀ z i, B z i = A i (e z i)) :
      LocalPlan ι 0 B
  | isometry {X Y : Type} [Fintype X] [Fintype Y]
      {A : Unit → ι → Wire X Y} (ha : ∀ i x, ‖A () i x‖ = ‖x‖) : LocalPlan ι 0 A
  | send {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
      {A : Z → ι → Wire X Y} {i : ι} (ha : OneMessage i A) : LocalPlan ι 1 A
  | serially {X Y T Z W : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z] [Fintype W]
      {k l : ℕ} {A : Z → ι → Wire X Y} {B : W → ι → Wire Y T}
      (ha : LocalPlan ι k A) (hb : LocalPlan ι l B)
      {C : Z × W → ι → Wire X T} (he : ∀ z w i, C (z,w) i = (B w i).comp (A z i)) :
      LocalPlan ι (k+l) C
  | adapt {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
      {W : Z → Type} [∀ z, Fintype (W z)] {k : ℕ}
      {A : Z → ι → Wire X Y} {B : (z : Z) → W z → ι → Wire Y T}
      {i : ι} (ha : OneMessage i A) (hb : ∀ z, LocalPlan ι k (B z))
      {C : (Σ z, W z) → ι → Wire X T} (he : ∀ z w j, C ⟨z,w⟩ j = (B z w j).comp (A z j)) :
      LocalPlan ι (k+1) C
  | carry {X Y Z U V P : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] [Fintype P] {k : ℕ}
      (e : U ≃ P × X) (f : V ≃ P × Y) {A : Z → ι → Wire X Y}
      (ha : LocalPlan ι k A) {B : Z → ι → Wire U V}
      (he : ∀ z i x p y, B z i x (f.symm (p,y)) = A z i (sliceWire e x p) y) :
      LocalPlan ι k B
  | wires {X Y Z U V : Type} [Fintype X] [Fintype Y] [Fintype Z]
      [Fintype U] [Fintype V] {k : ℕ} (e : U ≃ X) (f : V ≃ Y) {A : Z → ι → Wire X Y}
      (ha : LocalPlan ι k A) {B : Z → ι → Wire U V}
      (he : ∀ z i x y, B z i x (f.symm y) =
        A z i (WithLp.toLp 2 fun u => x (e.symm u)) y) : LocalPlan ι k B

/-- Both the local sequence and the global Kraus completeness are checked.
ProductAction tests all input product vectors. In particular it fixes
every column by product_column, hence the map on entangled inputs too. -/
def Executes (k : ℕ) (D : Channel Z (Register (ι → X)) (Register (ι → Y))) :=
  ∃ A : Z → ι → Wire X Y, LocalPlan ι k A ∧ ∀ z, ProductAction (D.K z) (A z)

theorem executes_serial {k l : ℕ} {D : Channel Z (Register (ι → X)) (Register (ι → Y))}
    {B : Channel W (Register (ι → Y)) (Register (ι → T))}
    (hd : Executes k D) (hb : Executes l B) : Executes (k+l) (serial D B) := by
  obtain ⟨A,hA,ha⟩ := hd
  obtain ⟨C,hC,hc⟩ := hb
  refine ⟨fun z i => (C z.2 i).comp (A z.1 i),.serially hA hC (fun _ _ _ => rfl),?_⟩
  intro z x
  change B.K z.2 (D.K z.1 (tensorKet x)) = _
  rw [ha,hc]
  rfl

end
end S7
