/-
Le Chen. Packing equal independent flat intervals with a final remainder. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatJoinMean
public import TetrominoDeposition.Ages.FlatJoinSquare
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {p r : ℝ}

lemma flat_join_step (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (X.score 0 t 0 0) 2 X.law) (b : ℝ) :
    (∫ ω, max (X.mean p 0 + b - X.score 0 (p+r) 0 0 ω) 0 ^ 2 ∂X.law) ≤
      Var[X.score 0 p 0 0; X.law] + ∫ ω, max (b - X.score 0 r 0 0 ω) 0 ^ 2 ∂X.law := by
  obtain ⟨U,V,hu,hv,hi,hs⟩ := flat_join h hk hp hr
  have hm : (∫ ω, U ω ∂X.law) = X.mean p 0 := hu.integral_eq
  have h₁ : Measurable (fun x : ℝ => (x-X.mean p 0)^2) :=
    (measurable_id.sub measurable_const).pow_const _
  have h₃ : Measurable (fun x : ℝ => max (b-x) 0 ^ 2) :=
    ((measurable_const.sub measurable_id).max measurable_const).pow_const _
  rw [variance_eq_integral hu.aemeasurable_snd]
  refine (flat_join_square (hu.memLp_iff.mpr (h₂ p hp)) (hv.memLp_iff.mpr (h₂ r hr))
    (h₂ _ (add_nonneg hp hr)) hi hm hs b).trans_eq ?_
  exact congrArg₂ (· + ·) (hu.comp h₁).integral_eq (hv.comp h₃).integral_eq

/-- The square of the positive deficit from the sum of the means costs
at most the sum of the variances. The remainder may be zero. -/
lemma flat_join_iter (h : LineInput.{v}) (hk : X.KernelInput) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h₂ : ∀ t : ℝ, 0 ≤ t → MemLp (X.score 0 t 0 0) 2 X.law) (n : ℕ) :
    (∫ ω, max (n*X.mean p 0 + X.mean r 0 - X.score 0 (n*p+r) 0 0 ω) 0 ^ 2 ∂X.law) ≤
      n * Var[X.score 0 p 0 0; X.law] + Var[X.score 0 r 0 0; X.law] := by
  induction n with
  | zero =>
    have hv := h₂ r hr
    simp only [Nat.cast_zero,zero_mul,zero_add]
    rw [variance_eq_integral hv.aestronglyMeasurable.aemeasurable]
    have hm : MemLp (fun _ : Ω => X.mean r 0) 2 X.law := memLp_const _
    refine integral_mono (hm.sub hv).pos_part.integrable_sq (hv.sub hm).integrable_sq ?_
    intro ω
    exact (flat_positive_square le_rfl).trans_eq (sub_sq_comm _ _)
  | succ n ih =>
    rw [Nat.cast_succ,show ((n:ℝ)+1)*p+r = p+(n*p+r) by ring,
      show ((n:ℝ)+1)*X.mean p 0 + X.mean r 0 =
        X.mean p 0 + (n*X.mean p 0 + X.mean r 0) by ring]
    refine (flat_join_step h hk hp (by positivity) h₂ _).trans
      ((add_le_add le_rfl ih).trans_eq ?_)
    ring

end TetrominoDeposition.Ages.Diagram
