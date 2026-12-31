/-
Le Chen. Transfer of both power conclusions to every realization at the fixed fraction. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {Ω' : Type*} [MeasurableSpace Ω'] {Y : Diagram Ω'}

/-- Both sticky score scales are functions of the fraction and the
common score field law. Thus we can work with one stationary measure
in the record argument. -/
lemma flat_same (hα : X.α = Y.α) (p : ℝ) :
    IdentDistrib (X.score 0 p 0 0) (Y.score 0 p 0 0) X.law Y.law := by
  have he := score_field_same X Y hα
  have hm : Measurable (fun S : ScoreField => X.d*(S 0 (X.slab 0 p) .output (0/X.d)).1 -
    X.drift*p) := (measurable_const.mul measurable_id.eval.eval.eval.eval.fst).sub measurable_const
  have hs := he.comp hm
  unfold score
  have hd : Y.d = X.d := by unfold d; rw [hα]
  have hr : Y.drift = X.drift := by unfold drift; rw [hd,hα]
  have hw : Y.slab 0 p = X.slab 0 p := by unfold slab physical; rw [hα]
  rw [hd,hr,hw]
  exact hs

lemma flat_envelope_same (hα : X.α = Y.α) (θ : ℝ) :
    X.envelope 0 θ = Y.envelope 0 θ := by
  have hfl (p : ℝ) : X.fluct p 0 = Y.fluct p 0 := by
    have he := flat_same hα p
    have hm : Measurable (fun x : ℝ => |x-X.mean p 0|) := by fun_prop
    have hm' : X.mean p 0 = Y.mean p 0 := he.integral_eq
    unfold fluct
    rw [← hm']
    exact (he.comp hm).integral_eq
  funext t
  simp only [envelope,hfl]

lemma speed_gap_same {cap ξ q c C : ℝ} (hα : X.α = Y.α) (hg : X.SpeedGap cap ξ q c C) :
    Y.SpeedGap cap ξ q c C := by
  unfold SpeedGap slope cutoff feasible curvature
  rw [← speed_same X Y hα,← flat_envelope_same hα]
  exact hg

end Diagram

end TetrominoDeposition.Ages
