/-
The sticky mean `X.mean p u` depends only on `X.α` (like `X.speed`), and pre-space choices
of the speed and mean functions from a reference diagram at a given fraction `α`. Used to
choose box test families `F` before the space and diagram.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LineScoreTails
public import TetrominoDeposition.Mix.SlopeRange.PreSpaceSecants
public import TetrominoDeposition.Cell.ComparisonLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell
open Ages (Diagram)

universe u

lemma mean_eq_of_alpha_eq {S₁ S₂ : Type u} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {X : Diagram S₁} {Y : Diagram S₂} (hXY : X.α = Y.α) (p : ℝ) (u : ℝ) :
    X.mean p u = Y.mean p u := by
  have hYc : MarkedClocks X.α Y.law Y.N Y.B := by rw [hXY]; exact Y.clocks
  have hd : Y.d = X.d := by unfold Diagram.d; rw [hXY]
  have hdr : Y.drift = X.drift := by unfold Diagram.drift; rw [hd, hXY]
  have hph : Y.physical p = X.physical p := by unfold Diagram.physical; rw [hXY]
  let T : Time := X.physical p
  have hTst : (0 : Time) ≤ T := bot_le
  have hYX : u / Y.d = u / X.d := by rw [hd]
  -- Direct integral equality of `scoreFromZero` via `input_law`, following `velocity_same`.
  have hsf : ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω ∂X.law =
      ∫ ω, scoreFromZero Y.N (marks ∘ Y.B) .output (u / X.d) 0 T ω ∂Y.law := by
    have hl : IdentDistrib (fun ω => (X.N ω, marks (X.B ω)))
        (fun ω => (Y.N ω, marks (Y.B ω))) X.law Y.law :=
      (input_law X.clocks hYc).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))
    have e := (hl.comp scores_meas).comp (observe_meas .output (u / X.d) T 0).fst
    have e₁ : (fun ω => scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω) =ᵐ[X.law]
        fun ω => (observe .output (u / X.d) T 0 (readScores (X.N ω, marks (X.B ω)))).1 := by
      filter_upwards [search_event X.clocks.1] with ω hω
      rw [scores_eq hω.1 hω.2]; rfl
    have e₂ : (fun ω => scoreFromZero Y.N (marks ∘ Y.B) .output (u / X.d) 0 T ω) =ᵐ[Y.law]
        fun ω => (observe .output (u / X.d) T 0 (readScores (Y.N ω, marks (Y.B ω)))).1 := by
      filter_upwards [search_event hYc.1] with ω hω
      rw [scores_eq hω.1 hω.2]; rfl
    rw [integral_congr_ae e₁, integral_congr_ae e₂]
    exact e.integral_eq
  have hIX : (∫ ω, lineScore (X.N ω) (marks (X.B ω)) 0 (initialWindow T) .output (u / X.d) ∂X.law) =
      ∫ ω, scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) 0 T ω ∂X.law := by
    have hw : (⟨((0 : Time), T), hTst⟩ : Window) = initialWindow T := rfl
    have e := (SpatialTest.window_law X.clocks (s := (0 : Time)) (t := T) hTst 0 (u / X.d)).integral_eq
    simpa only [tsub_zero, hw] using e
  have hIY : (∫ ω, lineScore (Y.N ω) (marks (Y.B ω)) 0 (initialWindow T) .output (u / X.d) ∂Y.law) =
      ∫ ω, scoreFromZero Y.N (marks ∘ Y.B) .output (u / X.d) 0 T ω ∂Y.law := by
    have hw : (⟨((0 : Time), T), hTst⟩ : Window) = initialWindow T := rfl
    have e := (SpatialTest.window_law hYc (s := (0 : Time)) (t := T) hTst 0 (u / Y.d)).integral_eq
    rw [hYX] at e
    simpa only [tsub_zero, hw] using e
  have hmx := mean_sticky_eq_lineScore X u p (initialWindow T) rfl
  have hmy := mean_sticky_eq_lineScore Y u p (initialWindow T) (by rw [hph])
  have hmy' : Y.mean p u = X.d * (∫ ω, lineScore (Y.N ω) (marks (Y.B ω)) 0
      (initialWindow T) .output (u / X.d) ∂Y.law) - X.drift * p := by
    rw [hmy, hd, hdr]
  rw [hmx, hmy', hIX, hIY, hsf]

end TetrominoDeposition.Mix
