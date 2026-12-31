/-
Le Chen. Tail estimate for a finite box before the final interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TransferEndpoint
public import TetrominoDeposition.Ages.ScoreInput
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u p τ B w : ℝ}

lemma transfer_fluct (h : LineInput.{v}) (hb : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hp : 0 ≤ p) (y : ℤ) :
    Integrable (fun ω => |X.score 0 p u y ω - X.mean p u|) X.law ∧
      (∫ ω, |X.score 0 p u y ω - X.mean p u| ∂X.law) = X.fluct p u := by
  have hi := ((hb.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 p hp).1
  have hm : Measurable (fun s : ℝ => |s-X.mean p u|) :=
    continuous_abs.measurable.comp (measurable_id.sub measurable_const)
  have hh := (X.score_law h 0 p u y).comp hm
  exact ⟨hh.integrable_iff.mpr (hi.sub (integrable_const _)).abs, hh.integral_eq⟩

lemma transfer (h : LineInput.{v}) (hk : X.KernelInput) (hb : X.ScoreBounds a c C)
    (hu : |u| ≤ a) (hp : 0 ≤ p) (ht : 0 ≤ τ) {i : ℤ}
    (hs : ∀ x : ℤ, |(x:ℝ)-i| ≤ w → 3/4 ≤ X.law.real (X.success 0 τ u B x 0))
    (F : Finset ℤ) (hF : ∀ x ∈ F, ∀ y ∈ F, (x:ℝ)-y ≤ w) (z : ℝ) (hz : 0 < z) :
    X.law.real {ω | ∃ x ∈ F, z < X.score 0 p u x ω + τ*X.speed u - X.mean (p+τ) u - B} ≤
      4*X.fluct (p+τ) u / (3*z) := by
  obtain ⟨y,hy⟩ := transfer_endpoint h hk hp ht hs F hF
  obtain ⟨hi,he⟩ := transfer_fluct h hb hu (add_nonneg hp ht) y
  have hle : z * X.law.real {ω | z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u|} ≤
      X.fluct (p+τ) u := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hz.le)
      ((mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ => abs_nonneg _) hi z).trans_eq he)
    intro ω hω
    change z < |X.score 0 (p+τ) u y ω - X.mean (p+τ) u| at hω
    exact hω.le
  rw [le_div_iff₀ (mul_pos (by norm_num) hz)]
  linarith only [hle, mul_le_mul_of_nonneg_left (hy z) hz.le]

end TetrominoDeposition.Ages.Diagram
