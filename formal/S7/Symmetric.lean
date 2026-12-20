module

public import S7.Potential
public import S7.Margins

/-! Exact evaluation of the common height integral on symmetric inputs.
The integral is in nats. Only the final rate is expressed in bits. -/
@[expose] public section
namespace S7
open Finset MeasureTheory Real Set
noncomputable section
variable {ι : Type*} [DecidableEq ι]

theorem equal_party {P : Finset ι} {i : ι} (hi : i ∈ P) (x : ℝ) :
    partyS P (fun _ => x) i = f (((P.card:ℝ)-1)*x^2) * log 2 := by
  have hc : ((P.erase i).card:ℝ) = (P.card:ℝ)-1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  simp only [partyS, sum_const, nsmul_eq_mul, hc]
  ring_nf

theorem equal_speed {P : Finset ι} {i : ι} (hi : i ∈ P) (hr : 2 ≤ P.card)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    totalOwn P (fun _ => x) t =
      ((P.card:ℝ)/2) * speed (P.erase i) (fun _ => x) x t := by
  have hc : ((P.erase i).card:ℝ) = (P.card:ℝ)-1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  have hb : 0 < (P.card:ℝ)-1 := by
    have e : (2:ℝ) ≤ P.card := by exact_mod_cast hr
    linarith
  by_cases h : t < x
  · simp only [totalOwn,speed,detSpeed,detPath,pool,moving,ite_eq_left h,min_eq_right h.le,
      sum_const,nsmul_eq_mul,hc,mul_one,one_mul]
    rw [show (P.card:ℝ)*t-t = ((P.card:ℝ)-1)*t by ring]
    field_simp
    ring
  simp [totalOwn,speed,detSpeed,moving,h]

theorem commonJ_equal {P : Finset ι} (hr : 2 ≤ P.card) {x : ℝ}
    (hx : 0 ≤ x) (hm : (P.card:ℝ)*x ≤ 1) :
    commonJ P (fun _ => x) = ((P.card:ℝ)/2) * (f (((P.card:ℝ)-1)*x^2) * log 2) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hh : ∑ _j ∈ P, x ≤ 1 := by simpa using hm
  have hv := (speed_integral (a:=fun _ => x) hi (fun _ _ => hx) hh).2
  rw [equal_party hi] at hv
  rw [← hv, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    (fun t ht => equal_speed hi hr x ht.1)

theorem potential_equal {P : Finset ι} (hr : 2 ≤ P.card) {x : ℝ}
    (hx : 0 ≤ x) (hm : (P.card:ℝ)*x ≤ 1) :
    potential P (fun _ => x) = (P.card:ℝ)/(2*((P.card:ℝ)-1)) *
      f (((P.card:ℝ)-1)*x^2) * log 2 := by
  have hs := sum_congr rfl (s₁:=P) (fun i hi => equal_party hi x)
  unfold potential
  rw [hs,sum_const,nsmul_eq_mul,commonJ_equal hr hx hm, div_mul_eq_div_div]
  ring

theorem potential_W {P : Finset ι} (hr : 2 ≤ P.card) :
    potential P (fun _ => 1/(P.card:ℝ)) = rate P.card * log 2 := by
  have h : (2:ℝ) ≤ P.card := by exact_mod_cast hr
  have h0 : 0 < (P.card:ℝ) := by linarith
  rw [potential_equal hr (by positivity) (by field_simp; exact le_rfl), f_symmetric h]
  rfl

end
end S7
