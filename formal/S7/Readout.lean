module

public import S7.LabelJoin

/-! Output wires and the local partial trace. A frame maps each joint label
to the amplitude vector of the remaining data. No label is measured here. -/
@[expose] public section
namespace S7
open Finset Real
noncomputable section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000

structure Readout (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (m : ℕ) (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  part : Stripe ι m → G →ₗ[ℂ] DataSpace ι ν
  norm : ∀ y, ∑ o, ‖part o y‖^2 = ‖y‖^2

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {r m l t : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def bareReadout (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] :
    Readout ι ν 0 (DataSpace ι ν) where
  part _ := LinearMap.id
  norm y := by simp [Stripe, Digit]

def nextReadout {i : ι} (R : Receivers i r) (m : ℕ) (S : Readout ι ν l G) :
    Readout ι ν (m+l) (Labels r m G) where
  part o :=
    let pq := (joinColumns (ι:=ι) (digitPair (rfl : m+l = m+l))).symm o
    { toFun := fun v => S.part pq.2 (v (pq.1 i) (fun j => pq.1 (R.sites j)))
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  norm y := by
    let e := joinColumns (ι:=ι) (digitPair (rfl : m+l = m+l))
    let u := labelOwners R (Digit m)
    change ∑ o, ‖S.part (e.symm o).2 (y ((u (e.symm o).1).1) (u (e.symm o).1).2)‖^2 = _
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,S.norm]
    rw [← Equiv.sum_comp u.symm]
    simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]

def ShowsTarget (S : Readout ι ν m G) (y : G) (v : DataSpace ι ν) : Prop :=
  ∀ o, S.part o y = target ι (2^m) o • v

theorem bare_shows [Nonempty ι] (v : DataSpace ι ν) :
    ShowsTarget (bareReadout ι ν) v v := by
  intro o
  rw [target_zero,one_smul]
  rfl

theorem next_shows {i : ι} (R : Receivers i r) (m : ℕ) {S : Readout ι ν l G}
    {y : G} {v : DataSpace ι ν} (hs : ShowsTarget S y v) :
    ShowsTarget (nextReadout R m S) (addLabels r m G y) v := by
  let : Nonempty ι := ⟨i⟩
  let e := joinColumns (ι:=ι) (digitPair (rfl : m+l=m+l))
  intro o
  obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective o
  change S.part (e.symm (e (p,q))).2
    (recoveredTarget (Digit m) r y ((e.symm (e (p,q))).1 i)
      (fun j => (e.symm (e (p,q))).1 (R.sites j))) =
    target ι (2^(m+l)) (joinColumns (digitPair rfl) (p,q)) • v
  rw [Equiv.symm_apply_apply,target_split,target_owners R]
  simp only [recoveredTarget,flagged,idealBlock,PiLp.smul_apply,map_smul,mul_smul]
  split <;> simp [hs _]


variable [FiniteDimensional ℂ G] [CompleteSpace G]

abbrev Unused (ι ν : Type) (l : ℕ) := Config ι ν × Stripe ι l

/-- The environment consists of the residual data and the unused suffix of
each local index. Each output wire keeps exactly its first t digits. -/
def readChannel (S : Readout ι ν m G) (h : t+l=m) :
    Channel (Unused ι ν l) G (OutSpace ι (2^t)) where
  K z := LinearMap.toContinuousLinearMap {
    toFun y := WithLp.toLp 2 fun o => S.part (joinColumns (digitPair h) (o,z.2)) y z.1
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  complete := by
    apply complete_of_norms
    intro y
    rw [← S.norm y, ← Equiv.sum_comp (joinColumns (ι:=ι) (digitPair h)),Fintype.sum_prod_type]
    let f := fun o u w => ‖S.part (joinColumns (digitPair h) (o,u)) y w‖^2
    simp only [Fintype.sum_prod_type,PiLp.norm_sq_eq_of_L2]
    change (∑ w, ∑ u, ∑ o, f o u w) = ∑ o, ∑ u, ∑ w, f o u w
    rw [sum_comm]
    simp_rw [show ∀ u, (∑ w, ∑ o, f o u w) = ∑ o, ∑ w, f o u w from fun _ => sum_comm]
    exact sum_comm

theorem read_ideal [Nonempty ι] {S : Readout ι ν m G} (h : t+l=m) {y : G}
    {v : DataSpace ι ν} (hs : ShowsTarget S y v) (hv : ‖v‖ = 1) :
    vectorState y ∘ pull (readChannel S h) = vectorState (target ι (2^t)) := by
  have he (z : Unused ι ν l) : (readChannel S h).K z y =
      (target ι (2^l) z.2 * v z.1) • target ι (2^t) := by
    ext o
    change S.part (joinColumns (digitPair h) (o,z.2)) y z.1 =
      (target ι (2^l) z.2 * v z.1) * target ι (2^t) o
    rw [hs, target_split,PiLp.smul_apply,smul_eq_mul]
    ring
  funext M
  rw [Function.comp_apply,pull_vector]
  simp only [he,vector_rescale,norm_mul,mul_pow,← sum_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul,← PiLp.norm_sq_eq_of_L2 _ (target ι (2^l)),target_unit (ι:=ι) (d:=2^l) (by positivity),
    one_pow,one_mul,← PiLp.norm_sq_eq_of_L2 _ v,hv,one_pow,one_mul]

end
end S7
