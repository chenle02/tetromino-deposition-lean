/-
Le Chen. Mean change and variation of the output on the common suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.OutputVariationDef
public import TetrominoDeposition.Ages.PinnedInputDef
public import TetrominoDeposition.Ages.ScoreLaw
import TetrominoDeposition.Cell.AgeDifference
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma changed_score (h : LineInput.{v}) (u T z : ℝ) (i : ℤ) :
    Integrable (X.changedScore u T z i) X.law ∧
    (∫ ω, X.changedScore u T z i ω ∂X.law) =
      X.mean (T+z) u - X.mean z u - X.mean T u := by
  have ha := X.score_integrable h 0 (z+T) u i
  have hb := X.score_integrable h 0 z u 0
  have hc := X.score_integrable h z T u i
  have hd : Integrable (fun ω => X.score 0 (z+T) u i ω - X.score 0 z u 0 ω) X.law := ha.sub hb
  refine ⟨hd.sub hc,?_⟩
  unfold changedScore mean
  rw [integral_sub hd hc,integral_sub ha hb,
    (X.score_law h 0 (z+T) u i).integral_eq,(X.score_law h z T u i).integral_eq,add_comm z T]

/-- Shift both gradients in the same score field. -/
lemma changed_edge (h : LineInput.{v}) (u T z : ℝ) (i : ℤ) :
    (∫ ω, |X.changedScore u T z (i+1) ω - X.changedScore u T z i ω| ∂X.law) =
      X.ageDistance u (T+z) T := by
  let F := fun (S : ScoreField) =>
    |X.d * bond S (X.slab 0 (z+T)) (u/X.d) 0 - X.d * bond S (X.slab z T) (u/X.d) 0|
  have hm : Measurable F := continuous_abs.measurable.comp
    ((measurable_const.mul (bond_meas _ _ _)).sub (measurable_const.mul (bond_meas _ _ _)))
  have hs := (h.2.2.2.1.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
    (cell_inputs X.clocks)).1 i
  have he (ω : Ω) : X.changedScore u T z (i+1) ω - X.changedScore u T z i ω =
      X.gradient 0 (z+T) u i ω - X.gradient z T u i ω := by
    unfold changedScore
    linarith only [X.score_diff 0 (z+T) u i ω,X.score_diff z T u i ω]
  simp only [he,ageDistance,add_comm T z,add_sub_cancel_right]
  simpa only [F,comp_apply,gradient,bond,shift,zero_add,add_comm (1:ℤ) i] using
    (hs.comp hm).integral_eq

lemma changed_variation (h : LineInput.{v}) (u T z : ℝ) (N : ℕ) :
    Integrable (X.changedVariation u T z N) X.law ∧
    (∫ ω, X.changedVariation u T z N ω ∂X.law) = N * X.ageDistance u (T+z) T := by
  let f (i : ℕ) (ω : Ω) := |X.changedScore u T z (i+1:ℕ) ω - X.changedScore u T z i ω|
  have hi (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (f i) X.law :=
    ((X.changed_score h u T z (i+1:ℕ)).1.sub (X.changed_score h u T z i).1).abs
  refine ⟨integrable_finsetSum _ hi,(integral_finsetSum _ hi).trans ?_⟩
  simp only [f,Nat.cast_add,Nat.cast_one,X.changed_edge h,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

end TetrominoDeposition.Ages.Diagram
