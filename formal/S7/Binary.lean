module

public import S7.Program

/-! Realizing every coordinate step by two complex Kraus outcomes.
The two posterior W vectors coincide in the phase-corrected coordinates. -/
@[expose] public section
namespace S7
open Finset Real ComplexConjugate
noncomputable section

def signedB (u : ℝ) (z : Bool) : ℂ :=
  if z then Complex.I * (√(u/2):ℂ) else -(Complex.I * (√(u/2):ℂ))

theorem signed_norm {u : ℝ} (hu : 0 ≤ u) (z : Bool) :
    Complex.normSq (signedB u z) = u/2 := by
  cases z <;> simp [signedB,Complex.normSq_mul,Complex.normSq_ofReal,
    mul_self_sqrt hu]

def weak (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : Tri Bool where
  A := fun _ => ↑(√(1/2:ℝ))
  B := signedB u
  C := fun _ => ↑(√((1-u)/2))
  col0 := by
    rw [Fintype.sum_bool,Complex.normSq_ofReal,mul_self_sqrt (by norm_num)]
    norm_num
  col1 := by
    rw [Fintype.sum_bool,signed_norm hu,signed_norm hu,Complex.normSq_ofReal,
      mul_self_sqrt (by linarith)]
    ring
  orth := by simp [signedB]

variable {ι : Type} [DecidableEq ι] {P : Finset ι} {a b : ι → ℝ} {i : ι}

theorem weak_born (hi : i ∈ P) (h : Valid P a) (u : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (z : Bool) :
    born (weak u hu hu') P i a z = 1/2 := by
  have he : (signedB u z).re = 0 := by cases z <;> simp [signedB]
  have hv : vac P a * vac P a = 1 - ∑ j ∈ P, a j := mul_self_sqrt (sub_nonneg.mpr h.norm)
  unfold born vacuumMass vAmp alpha gamma
  simp only [weak,Complex.normSq_add,Complex.normSq_ofReal,
    signed_norm hu, hv,mul_self_sqrt (h.nn i hi),mul_self_sqrt (by norm_num : 0 ≤ (1/2:ℝ)),
    mul_self_sqrt (by linarith : 0 ≤ (1-u)/2),map_mul,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,he,sum_erase_eq_sub hi]
  ring

theorem weak_on (h : Valid P a) (hi : i ∈ P) (hp : 0 < a i)
    (hb : 0 ≤ b i) (hle : b i ≤ a i) (hj : ∀ j ∈ P.erase i, b j = a j) :
    ∃ c, Valid P c ∧ (∀ j ∈ P, c j = b j) ∧
      Trial P a (evalAt c) (fun j => if j = i then partyS P a i - partyS P c i else 0) := by
  let u := 1 - b i/a i
  have hu : 0 ≤ u := sub_nonneg.mpr ((div_le_one hp).mpr hle)
  have hu' : u ≤ 1 := sub_le_self _ (div_nonneg hb hp.le)
  let K := weak u hu hu'
  let c := child K P i a true
  have he (z) : born K P i a z = 1/2 := weak_born hi h u hu hu' z
  have hal (z) : alpha K z = 1/2 := by
    simp only [alpha,K,weak,Complex.normSq_ofReal,mul_self_sqrt (by norm_num : 0 ≤ (1/2:ℝ))]
  have hga (z) : gamma K z = (1-u)/2 := by
    simp only [gamma,K,weak,Complex.normSq_ofReal,mul_self_sqrt (by linarith : 0 ≤ (1-u)/2)]
  have hc (z) : child K P i a z = c := by
    funext j
    unfold c child
    simp only [he,hal,hga]
  have hm (j) (hj' : j ∈ P) : c j = b j := by
    unfold c child
    rw [he,hal,hga]
    split
    next e =>
      rw [e]
      unfold u
      field_simp
      ring
    next e =>
      rw [(hj j (mem_erase.mpr ⟨e,hj'⟩))]
      ring
  refine ⟨c,child_valid K hi h true,hm,?_⟩
  · have ht := Trial.measure K (X:=fun _ => evalAt c) (D:=fun _ => 0) hi h
      (fun z => by rw [← hc z]; exact .leaf (child_valid K hi h z))
    have hx : mix (born K P i a) (fun _ => evalAt c) = evalAt c := by
      funext f; rw [mix,← sum_mul,born_total K hi h,one_mul]
    have ho : own K P i a (fun _ => 0) =
        fun j => if j = i then partyS P a i - partyS P c i else 0 := by
      funext j
      simp only [own,hc,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,← sum_mul,
        born_total K hi h,one_mul]
    rwa [hx,ho] at ht

theorem weak_trial {g : ℝ} (h : Decrease P a b g) :
    ∃ i ∈ P, ∃ c, Valid P c ∧ (∀ j ∈ P, c j = b j) ∧
      Trial P a (evalAt c) (fun j => if j = i then partyS P a i - partyS P c i else 0) ∧
      ∀ j ∈ P.erase i, g*log 2 ≤ partyS P a j - partyS P c j := by
  obtain ⟨i,hi,hp,hb,hle,hj⟩ := h.single
  obtain ⟨c,hc,hm,ht⟩ := weak_on (b:=b) h.start hi hp hb hle (fun j he => (hj j he).1)
  refine ⟨i,hi,c,hc,hm,ht,?_⟩
  intro j hj'
  have hs : partyS P c j = partyS P b j := by
    rw [partyS,partyS,hm j (mem_of_mem_erase hj'),sum_congr rfl (fun k hk =>
      hm k (mem_of_mem_erase (show k ∈ P.erase j from hk)))]
  rw [hs]
  exact (hj j hj').2

end
end S7
