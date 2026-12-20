module
public import S7.Heights

/-! The common potential in nats. -/
@[expose] public section
namespace S7
open Finset MeasureTheory Real Set
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def partyS (P : Finset ι) (a : ι → ℝ) (i : ι) :=
  f (a i * ∑ j ∈ P.erase i, a j) * log 2
def totalOwn (P : Finset ι) (a : ι → ℝ) (t : ℝ) :=
  moving P a t / t * w (t*(pool P a t - t))
def commonJ (P : Finset ι) (a : ι → ℝ) := ∫ t in (0:ℝ)..1, totalOwn P a t
def potential (P : Finset ι) (a : ι → ℝ) :=
  ((∑ i ∈ P, partyS P a i) - commonJ P a) / ((P.card:ℝ)-1)

theorem own_erase {P : Finset ι} {i : ι} (hi : i ∈ P) (a : ι → ℝ) (t : ℝ) :
    totalOwn P a t = ownSum (P.erase i) a (a i) t := by
  have hm : moving P a t = (if t < a i then (1:ℝ) else 0) + moving (P.erase i) a t :=
    (add_sum_erase _ (fun j => if t < a j then (1:ℝ) else 0) hi).symm
  have he : pool P a t = min (a i) t + pool (P.erase i) a t :=
    (add_sum_erase _ (fun j => min (a j) t) hi).symm
  unfold totalOwn ownSum
  rw [hm,he,add_sub_assoc]
  by_cases h : t < a i
  · simp only [ite_eq_left h,min_eq_right h.le,add_sub_cancel]
    ring
  simp [h]

theorem potential_erase {P : Finset ι} {i : ι} (hi : i ∈ P) (hr : 2 ≤ P.card)
    (a : ι → ℝ) :
    ((P.card:ℝ)-1)*potential P a =
      (∑ j ∈ P.erase i, partyS P a j)-heightU (P.erase i) a (a i) := by
  have hp : (P.card:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ P.card := by exact_mod_cast hr
    linarith
  have he : commonJ P a = heightJ (P.erase i) a (a i) := by
    unfold commonJ heightJ
    exact intervalIntegral.integral_congr fun t _ => own_erase hi a t
  unfold potential heightU
  rw [mul_div_cancel₀ _ hp,he,sum_erase_eq_sub hi]
  unfold partyS
  ring

theorem receiver_potential {κ : Type*} {P : Finset ι} {i : ι}
    (hi : i ∈ P) (hr : 2 ≤ P.card) (a : ι → ℝ) (O : Finset κ)
    (p alpha gamma : κ → ℝ) (a' : κ → ι → ℝ)
    (ha : ∀ j ∈ P, 0 ≤ a j) (hn : ∑ j ∈ P, a j ≤ 1)
    (hp : ∀ z ∈ O, 0 ≤ p z) (hp' : ∑ z ∈ O, p z = 1)
    (hα : ∀ z ∈ O, 0 ≤ alpha z) (hγ : ∀ z ∈ O, 0 ≤ gamma z)
    (hbound : ∀ z ∈ O, a i*gamma z + (∑ j ∈ P.erase i, a j)*alpha z ≤ p z)
    (h₁ : ∑ z ∈ O, alpha z = 1) (h₂ : ∑ z ∈ O, gamma z ≤ 1)
    (hi' : ∀ z ∈ O, a' z i = a i*gamma z / p z)
    (hj' : ∀ z ∈ O, ∀ j ∈ P.erase i, a' z j = alpha z / p z * a j) :
    (∑ j ∈ P.erase i, partyS P a j) -
      (∑ z ∈ O, p z * ∑ j ∈ P.erase i, partyS P (a' z) j) ≤
      ((P.card:ℝ)-1)*(potential P a - ∑ z ∈ O, p z*potential P (a' z)) := by
  have hh := instrument_U O p alpha gamma (I:=P.erase i) (b:=a)
    (fun j hj => ha j (mem_of_mem_erase hj)) (ha i hi)
    (by rw [add_sum_erase _ _ hi]; exact hn) hp hp' hα hγ hbound h₁ h₂
  refine local_receiver_bound O p _ _ _ _ _ _ _ (potential_erase hi hr a)
    (fun z hz => ?_) hh
  rw [potential_erase hi hr (a' z),hi' z hz]
  have he : ∀ t, pool (P.erase i) (a' z) t =
      pool (P.erase i) (fun j => alpha z / p z*a j) t :=
    fun _ => sum_congr rfl fun j hj => by rw [hj' z hz j hj]
  have hm : ∀ t, moving (P.erase i) (a' z) t =
      moving (P.erase i) (fun j => alpha z / p z*a j) t :=
    fun _ => sum_congr rfl fun j hj => by rw [hj' z hz j hj]
  have es : ∑ j ∈ P.erase i, a' z j = ∑ j ∈ P.erase i, alpha z / p z * a j :=
    sum_congr rfl (hj' z hz)
  unfold heightU heightJ ownSum
  simp only [he,hm,es]


theorem speed_integral {P : Finset ι} {a : ι → ℝ} {i : ι} (hi : i ∈ P)
    (ha : ∀ j ∈ P, 0 ≤ a j) (hn : ∑ j ∈ P, a j ≤ 1) :
    IntervalIntegrable (speed (P.erase i) a (a i)) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, speed (P.erase i) a (a i) t) = partyS P a i := by
  have hb := fun j (hj : j ∈ P.erase i) => ha j (mem_of_mem_erase hj)
  have hh : a i + ∑ j ∈ P.erase i, a j ≤ 1 := by rw [add_sum_erase _ _ hi]; exact hn
  have hc : ContinuousOn (pathS (P.erase i) a (a i)) (Icc 0 1) :=
    ((f_continuous.comp ((continuous_const.min continuous_id').mul
      (pool_cont (P.erase i) a))).mul continuous_const).continuousOn
  have hd := fun t (ht : t ∈ Ioo (0:ℝ) 1) => (path_right hb (ha i hi) hh ht.1).1
  have h := intervalIntegral.integrableOn_deriv_right_of_nonneg hc hd
    (fun t ht => (path_right hb (ha i hi) hh ht.1).2)
  have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h
  have h1 : ∀ j ∈ P, a j ≤ 1 := fun j hj => (Finset.single_le_sum ha hj).trans hn
  have he : pool (P.erase i) a 1 = ∑ j ∈ P.erase i, a j :=
    sum_congr rfl fun j hj => min_eq_left (h1 j (mem_of_mem_erase hj))
  refine ⟨h',?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hc hd h']
  simp [pathS,detPath,partyS,min_eq_left (h1 i hi),min_eq_right (ha i hi),he]

theorem own_le_speed {P : Finset ι} {a : ι → ℝ} {i : ι} {t : ℝ}
    (hi : i ∈ P) (ha : ∀ j ∈ P, 0 ≤ a j) (hn : ∑ j ∈ P, a j ≤ 1) (ht : 0 < t) :
    (if t < a i then (1:ℝ) else 0) / t * w (t*(pool P a t-t)) ≤
      speed (P.erase i) a (a i) t := by
  have hb := fun j (hj : j ∈ P.erase i) => ha j (mem_of_mem_erase hj)
  have hh : a i + ∑ j ∈ P.erase i, a j ≤ 1 := by rw [add_sum_erase _ _ hi]; exact hn
  split
  next h =>
    have he : pool P a t = min (a i) t + pool (P.erase i) a t :=
      (add_sum_erase _ (fun j => min (a j) t) hi).symm
    have B := pool_bounds hb ht
    rw [he,min_eq_right h.le,add_comm t,add_sub_cancel_right]
    unfold speed detSpeed detPath
    rw [min_eq_right h.le,ite_eq_left h,one_mul]
    rcases B.1.eq_or_lt with h0|h0
    · simp [← h0]
    have hd : t * pool (P.erase i) a t ≤ 1/4 := by
      nlinarith [sq_nonneg (t-pool (P.erase i) a t),
        mul_self_le_mul_self (add_nonneg ht.le h0.le)
          (show t+pool (P.erase i) a t ≤ 1 by linarith [B.2.1])]
    have hw : 0 ≤ w (t*pool (P.erase i) a t) := by
      have hp := mul_nonneg ht.le h0.le
      simpa using w_mono (left_mem_Icc.mpr (by norm_num)) ⟨hp,hd⟩ hp
    rw [mul_add]
    apply le_add_of_le_of_nonneg
    · exact le_of_eq (by field_simp)
    exact mul_nonneg (div_nonneg hw (mul_nonneg ht.le h0.le))
      (mul_nonneg ht.le (moving_nn ..))
  rw [zero_div,zero_mul]
  exact (path_right hb (ha i hi) hh ht).2

theorem potential_nonneg {P : Finset ι} {a : ι → ℝ} (hr : 2 ≤ P.card)
    (ha : ∀ j ∈ P, 0 ≤ a j) (hn : ∑ j ∈ P, a j ≤ 1) :
    0 ≤ potential P a := by
  have h2 : (2:ℝ) ≤ P.card := by exact_mod_cast hr
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hd : IntervalIntegrable (totalOwn P a) volume 0 1 := by
    rw [show totalOwn P a = ownSum (P.erase i) a (a i) from funext (own_erase hi a)]
    exact (height_rep (fun j hj => ha j (mem_of_mem_erase hj)) (ha i hi)
      (by rw [add_sum_erase _ _ hi]; exact hn)).1
  have hv := fun j (hj : j ∈ P) => (speed_integral hj ha hn).1
  unfold potential commonJ
  refine div_nonneg (sub_nonneg.mpr ?_) (by linarith)
  have he : (∑ j ∈ P, partyS P a j) =
      ∫ t in (0:ℝ)..1, ∑ j ∈ P, speed (P.erase j) a (a j) t := by
    rw [intervalIntegral.integral_finsetSum hv]
    exact sum_congr rfl fun j hj => (speed_integral hj ha hn).2.symm
  rw [he]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hd
    (by
      have e : (fun t => ∑ j ∈ P, speed (P.erase j) a (a j) t) =
          ∑ j ∈ P, speed (P.erase j) a (a j) := by funext t; rw [Finset.sum_apply]
      rw [e]
      exact IntervalIntegrable.sum P hv) ?_
  intro t ht
  unfold totalOwn moving
  rw [Finset.sum_div,Finset.sum_mul]
  exact sum_le_sum fun j hj => own_le_speed hj ha hn ht.1


end
end S7
