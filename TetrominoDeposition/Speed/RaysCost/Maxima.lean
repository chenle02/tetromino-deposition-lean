/-
Le Chen. Normalized scores and interval maxima, with translated laws. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysCost.Translate
public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.TransferLayers
public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u ν h T C c : ℝ}

def point (X : Diagram Ω) (u T : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  (X.score 0 T u y ω - T * X.speed u) / D X u T

def readMax (X : Diagram Ω) (u T : ℝ) (F : Finset ℤ) (hF : F.Nonempty) (f : ℤ → ℝ) : ℝ :=
  F.sup' hF (fun y => (f y - T * X.speed u) / D X u T)

def peak (X : Diagram Ω) (u T a : ℝ) (F : Finset ℤ) (hF : F.Nonempty) (ω : Ω) : ℝ :=
  readMax X u T F hF (fun y => X.score a T u y ω)

lemma read_meas (X : Diagram Ω) (u T : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    Measurable (readMax X u T F hF) := by
  let g (y : ℤ) (f : ℤ → ℝ) := (f y - T * X.speed u) / D X u T
  have hm (y : ℤ) : Measurable (g y) :=
    ((measurable_pi_apply y).sub measurable_const).div_const _
  convert Finset.measurable_sup' hF (f := g) (fun i _ => hm i) using 1
  funext f
  simp only [readMax, Finset.sup'_apply, g]

lemma peak_law (X : Diagram Ω) (u T a : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    IdentDistrib (peak X u T a F hF) (peak X u T 0 F hF) X.law X.law := by
  have hm : Measurable (fun f : ℝ → ℝ → ℤ → ℝ => readMax X u T F hF (f T u)) :=
    (read_meas X u T F hF).comp measurable_id.eval.eval
  unfold peak
  simpa only [Function.comp_def, add_zero] using
    (X.score_field_law lineInput a 0).comp hm

lemma point_int (X : Diagram Ω) (u T : ℝ) (y : ℤ) : Integrable (point X u T y) X.law :=
  ((X.score_integrable lineInput 0 T u y).sub (integrable_const _)).div_const _

lemma point_eq (X : Diagram Ω) (u T : ℝ) (y : ℤ) :
    (∫ ω, point X u T y ω ∂X.law) = ∫ ω, point X u T 0 ω ∂X.law := by
  have hm : Measurable (fun s : ℝ => (s - T * X.speed u) / D X u T) :=
    (measurable_id.sub measurable_const).div_const _
  exact ((X.score_law lineInput 0 T u y).comp hm).integral_eq

lemma peak_int (X : Diagram Ω) (u T : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    Integrable (peak X u T 0 F hF) X.law :=
  Diagram.transfer_sup_integrable (point_int X u T) F hF

end TetrominoDeposition.Speed.RaysCost
