/-
Le Chen. Restricted rewards and sites of every full-time script. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Diameter (Action layer_const read_post readDecision read_site)

def cutSum (a b : Layer) (l : List Action) (X : AxisZ) : ℤ :=
  (((l.map (readDecision X)).filter (fun d => decide (a < d.post ∧ d.post ≤ b))).map
    Decision.reward).sum

lemma cutSum_meas (a b : Layer) (l : List Action) : Measurable (cutSum a b l) := by
  induction l with
  | nil => exact measurable_const
  | cons d l ih =>
    let g := Graphical.weight (Cell.cell d.1.tag.2) 0 d.2
    have hc := ((layer_const a).lt (read_post d)).inter ((read_post d).le (layer_const b))
    have h : cutSum a b (d::l) = fun X =>
        if a < (readDecision X d).post ∧ (readDecision X d).post ≤ b then
          g + cutSum a b l X else cutSum a b l X := by
      funext X
      simp only [cutSum,List.map_cons,List.filter_cons,decide_eq_true_eq]
      split <;> rfl
    rw [h]
    exact Measurable.ite hc (measurable_const.add ih) ih

def atCut (N : ℝ) (i : Script) (a : Layer) (X : AxisZ) : ℤ := (fullPath N i X).site a

lemma atCut_meas (N : ℝ) (i : Script) (a : Layer) : Measurable (atCut N i a) :=
  read_site _ _ _ (layer_const a)

lemma middleScore_meas (v N : ℝ) (i : Script) (a b : Layer) :
    Measurable (fun X => ((fullPath N i X).restrict a b).centered v) :=
  ((measurable_of_countable (fun n : ℤ => (n:ℝ))).comp (cutSum_meas a b i.2)).sub
    (measurable_const (a := v*(time b-time a)))

end TetrominoDeposition.Shells.Count
