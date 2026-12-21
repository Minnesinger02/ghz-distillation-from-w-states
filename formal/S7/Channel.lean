module

public import S7.TraceTests

/-! Finite Kraus channels, their dual action on binary effects, and the
two quadratic inequalities needed in the proof of (31). -/
@[expose] public section
namespace S7
open Finset ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H G Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [Fintype Z]

structure Channel (Z H G : Type) [Fintype Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  K : Z → H →L[ℂ] G
  complete : ∑ z, (adjoint (K z)).comp (K z) = 1

variable (D : Channel Z H G)

def pull (T : G →L[ℂ] G) := ∑ z, (adjoint (D.K z)).comp (T.comp (D.K z))

theorem pull_one : pull D 1 = 1 := by
  exact D.complete

theorem pull_star (T : G →L[ℂ] G) : star (pull D T) = pull D (star T) := by
  unfold pull
  rw [star_eq_adjoint,map_sum,star_eq_adjoint]
  simp only [adjoint_comp,adjoint_adjoint,comp_assoc]

theorem pull_mono : Monotone (pull D) := by
  intro S T h
  refine sum_le_sum fun z _ => ?_
  rw [ContinuousLinearMap.le_def,← comp_sub,← sub_comp]
  exact (ContinuousLinearMap.le_def.mp h).adjoint_conj _

theorem close_channel {ρ σ : QState H} {ε : ℝ} (h : Close ρ σ ε) :
    Close (ρ ∘ pull D) (σ ∘ pull D) ε := by
  intro M hm hu
  have h0 : pull D 0 = 0 := by simp [pull]
  exact h _ (h0 ▸ pull_mono D hm) ((pull_mono D hu).trans_eq (pull_one D))

theorem pull_inner (T : G →L[ℂ] G) (x y : H) :
    ⟪pull D T x,y⟫_ℂ = ∑ z, ⟪T (D.K z x),D.K z y⟫_ℂ := by
  simp only [pull,sum_apply,sum_inner,comp_apply,adjoint_inner_left]

theorem pull_vector (T : G →L[ℂ] G) (x : H) :
    vectorState x (pull D T) = ∑ z, vectorState (D.K z x) T := by
  exact (congrArg Complex.re (pull_inner D T x x)).trans (Complex.re_sum _ _)

theorem channel_norm (x : H) : ∑ z, ‖D.K z x‖^2 = ‖x‖^2 := by
  simpa only [pull_one,vector_one] using (pull_vector D 1 x).symm

theorem channel_schwarz (T : G →L[ℂ] G) (x : H) :
    vectorState x (star (pull D T)*pull D T) ≤ vectorState x (pull D (star T*T)) := by
  rw [vector_norm,pull_vector]
  simp only [vector_norm]
  let y := pull D T x
  have he : ∑ z, (⟪T (D.K z x),D.K z y⟫_ℂ).re = ‖y‖^2 := by
    rw [← Complex.re_sum,← pull_inner]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) y
  change ∑ z, RCLike.re ⟪T (D.K z x),D.K z y⟫_ℂ = ‖y‖^2 at he
  have h := sum_nonneg (s:=univ) (fun z _ => sq_nonneg ‖T (D.K z x)-D.K z y‖)
  simp only [norm_sub_sq (𝕜:=ℂ),sum_add_distrib,sum_sub_distrib,← mul_sum,he,
    channel_norm] at h
  change ‖y‖^2 ≤ _
  linarith

theorem channel_schwarz_left (T : G →L[ℂ] G) (x : H) :
    vectorState x (pull D T*star (pull D T)) ≤ vectorState x (pull D (T*star T)) := by
  simpa only [← pull_star,star_star] using channel_schwarz D (star T) x

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ G]

def push (A : H →L[ℂ] H) := ∑ z, (D.K z).comp (A.comp (adjoint (D.K z)))

theorem channel_trace (A : H →L[ℂ] H) :
    trState (push D A) = trState A ∘ pull D := by
  funext T
  have ht (z) :
      LinearMap.trace ℂ G (T.toLinearMap * ((D.K z).comp (A.comp (adjoint (D.K z)))).toLinearMap) =
      LinearMap.trace ℂ H (((adjoint (D.K z)).comp (T.comp (D.K z))).toLinearMap*A.toLinearMap) :=
    LinearMap.trace_comp_comm' ((adjoint (D.K z)).toLinearMap)
      ((T.comp ((D.K z).comp A)).toLinearMap)
  simp only [trState,Function.comp_apply,push,pull,ContinuousLinearMap.toLinearMap_sum,mul_sum,
    sum_mul,map_sum,ht]

end
end S7
