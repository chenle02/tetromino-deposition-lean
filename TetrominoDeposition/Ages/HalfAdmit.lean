/-
Le Chen. Halving a multiplier and bounding the least admissible dyadic. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.WideRiseCover
public import TetrominoDeposition.Ages.WidthOrder
public import TetrominoDeposition.Ages.EnvelopeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C γ M u θ cap T P : ℝ}

/-- When the allowance halves, the new width is no larger. Integrability
and the second moment bound pass to the smaller interval. -/
lemma half_admit (hl : LineInput.{v}) (hs : X.ScoreBounds a c C)
    (hv : X.SpeedInput a γ M) (hu : |u| ≤ a) (hc : 0 < cap) (hP : 2 ≤ P)
    (had : X.Admissible u θ cap T P)
    (h : ∀ r ∈ Icc 1 T, (∫ ω, X.shortfall u r ω ∂X.law) +
      Real.sqrt (∫ ω, (X.rise u r (X.localWidth u θ cap T P r) ω)^2 ∂X.law) ≤
        X.budget u θ T P r / 2) :
    X.Admissible u θ cap T (P/2) := by
  have hhalf : 1 ≤ P/2 := by linarith only [hP]
  refine ⟨hhalf, fun r hr => ?_⟩
  have hr' := zero_lt_one.trans_le hr.1
  have hD := budget_pos (θ := θ) hs hu hhalf hr
  have he : X.budget u θ T (P/2) r = X.budget u θ T P r / 2 := by
    unfold budget
    ring
  have hle : X.budget u θ T (P/2) r ≤ X.budget u θ T P r := by
    linarith only [hD,he]
  have hw : 0 ≤ X.localWidth u θ cap T (P/2) r :=
    (div_pos hD (cutoff_pos hv hc hr' hD u)).le
  have hw' : X.localWidth u θ cap T (P/2) r ≤ X.localWidth u θ cap T P r :=
    (width_allowance hv hc u hr' hD hle).2.2.1
  obtain ⟨hi,hj,_⟩ := had.2 r hr
  obtain ⟨hi',hm⟩ := rise_sq_mono hl hw hw' hj
  exact ⟨hi, hi', (add_le_add le_rfl (Real.sqrt_le_sqrt hm)).trans ((h r hr).trans_eq he.symm)⟩

lemma dyadic_bound {R : ℝ} (hR : 2 ≤ R)
    (h : ∀ P, R ≤ P → X.Admissible u θ cap T P → X.Admissible u θ cap T (P/2))
    {n : ℕ} (hn : IsLeast {m : ℕ | X.Admissible u θ cap T (2^m)} n) :
    (2:ℝ)^n ≤ R := by
  cases n with
  | zero => rw [pow_zero]; linarith only [hR]
  | succ m =>
    by_contra! hlt
    have hprev := h _ hlt.le hn.1
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hprev
    exact (Nat.not_succ_le_self m) (hn.2 (show m ∈ _ from hprev))

end TetrominoDeposition.Ages.Diagram
