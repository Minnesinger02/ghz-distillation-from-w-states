module

public import S7.PooledOptimal
public import S7.Supremum

/-! Realize each averaged decrease as a family of joint programs,
one for each physical sender and all its actual role permutations. -/
@[expose] public section
namespace S7
open Finset Equiv Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ}

def permute (a : ι → ℝ) (σ : Perm ι) (j : ι) := a (σ.symm j)
def orbit (a : ι → ℝ) : Collection ι := fun f => ∑ σ, f (permute a σ)
def inGroup (i s : ι) (σ : Perm ι) : ℝ := if σ i = s then 1 else 0
def pack (i s : ι) (a : ι → ℝ) := mix (inGroup i s) (fun σ => evalAt (permute a σ))

omit [DecidableEq ι] in
theorem perm_valid (h : Valid univ a) (σ : Perm ι) : Valid univ (permute a σ) :=
  ⟨fun _ _ => h.nn _ (mem_univ _),(Equiv.sum_comp σ.symm a).le.trans h.norm⟩

theorem perm_entropy (σ : Perm ι) (a : ι → ℝ) (j : ι) :
    partyS univ (permute a σ) j = partyS univ a (σ.symm j) := by
  unfold partyS permute
  rw [sum_erase_eq_sub (mem_univ j),sum_erase_eq_sub (mem_univ _),Equiv.sum_comp σ.symm a]

theorem perm_potential (σ : Perm ι) (a : ι → ℝ) :
    potential univ (permute a σ) = potential univ a := by
  have he : totalOwn univ (permute a σ) = totalOwn univ a := by
    funext t
    unfold totalOwn pool moving permute
    rw [Equiv.sum_comp σ.symm (fun j => if t < a j then (1:ℝ) else 0),
      Equiv.sum_comp σ.symm (fun j => min (a j) t)]
  unfold potential commonJ
  simp_rw [he,perm_entropy,Equiv.sum_comp σ.symm (partyS univ a)]

theorem orbit_split (i : ι) (a : ι → ℝ) : ∑ s, pack i s a = orbit a := by
  funext f
  rw [Finset.sum_apply]
  unfold pack mix inGroup orbit evalAt
  rw [sum_comm]
  simp [ite_mul]

theorem group_step (i s : ι) (hr : 2 ≤ Fintype.card ι)
    (h : Valid univ a) (hp : 0 < a i) (hn : 0 ≤ b i)
    (hl : b i ≤ a i) (he : ∀ j, j ≠ i → b j = a j) :
    Flow univ (pack i s a) (pack i s b)
      ((∑ σ, inGroup i s σ)*pay i a b/((Fintype.card ι:ℝ)-1)) := by
  let d := fun j => partyS univ a j-partyS univ b j
  let D := fun (σ : Perm ι) j => if j = σ i then d i else 0
  let R := (∑ σ, inGroup i s σ)*pay i a b/((Fintype.card ι:ℝ)-1)
  let H := (∑ σ, inGroup i s σ)*log 2
  have hr' : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hr
  have ht (σ) : Trial univ (permute a σ) (evalAt (permute b σ)) (D σ) := by
    obtain ⟨c,_,hc,ht⟩ := weak_on (b:=permute b σ) (perm_valid h σ) (mem_univ (σ i))
      (by simpa [permute]) (by simpa [permute]) (by simpa [permute])
      (fun j hj => he _ (by
        intro hji
        apply (mem_erase.mp hj).1
        exact (σ.symm_apply_eq.mp hji)))
    rw [show c = permute b σ from funext fun j => hc j (mem_univ _)] at ht
    simpa only [perm_entropy,symm_apply_apply] using ht
  let S := fun σ j => partyS univ (permute a σ) j-D σ j
  have hs (j) :
      (∑ σ, inGroup i s σ*S σ j) - pack i s b (ent univ j) =
      if j = s then 0 else R := by
    unfold pack mix ent evalAt
    rw [← sum_sub_distrib]
    by_cases hj : j = s
    · subst j
      rw [ite_eq_left rfl]
      apply sum_eq_zero
      intro σ _
      by_cases hx : σ i = s
      · simp [S,inGroup,hx,D,perm_entropy,d,show σ.symm s = i by rw [← hx,symm_apply_apply]]
      simp [inGroup,hx]
    rw [ite_eq_right hj]
    have hev : roleSum i s j d = R := by
      have h := role_average i s j d hj
      unfold d at h
      rw [sum_sub_distrib] at h
      exact (eq_div_iff (by linarith : (Fintype.card ι:ℝ)-1 ≠ 0)).mpr
        ((mul_comm _ _).trans h)
    rw [← hev]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hx : σ i = s <;> simp [inGroup,hx,S,D,d,perm_entropy,hj]
  let p : Program univ (inGroup i s) (permute a) (fun σ => evalAt (permute b σ)) D := {
    H := H
    h := fun j => if j = s then H else 0
    R := fun j => if j = s then H-R else 0
    s := S
    c := fun _ _ => 0
    nn := fun _ => by unfold inGroup; split <;> norm_num
    run := ht
    chain := by simp
    dpi := fun _ _ _ => by simp [S]
    feasible := by
      intro j _
      have hh := hs j
      change H - (if j = s then H else 0) + pack i s b (ent univ j) - _ ≤ _
      by_cases hj : j = s
      · subst j; simp at hh ⊢; linarith
      simp [hj,Ne.symm hj] at hh ⊢
      linarith
  }
  have hq : p.H - ∑ j, p.R j = R := by simp [p]
  have goal := Flow.joint p
  rw [hq] at goal
  exact goal

end
end S7
