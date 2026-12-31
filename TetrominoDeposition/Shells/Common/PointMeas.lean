/-
Le Chen. Read the two updated count fields measurably. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PointCodes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

private lemma point_increment_meas (u : ℝ) (e : Bool) (z : Tag) (s : Time) :
    Measurable (fun d : Code => increment (u,0) d e z s) := by
  refine measurable_from_prod_countable_right fun n => ?_
  induction n with
  | zero =>
    simp only [increment,Finset.range_zero,Finset.filter_empty,Finset.card_empty]
    exact measurable_const
  | succ n ih =>
    simp only [point_increment,pointTerm]
    have hp : Measurable (fun f : ℕ → Point => f n) := measurable_pi_apply n
    have ht : Measurable (fun f : ℕ → Point => if e then u+(f n).1 else -(u+(f n).1)) := by
      have h := (measurable_const (a := u)).add hp.fst
      cases e
      · exact h.neg
      · exact h
    exact ih.add (Measurable.ite ((measurableSet_eq_fun hp.snd
      measurable_const).inter ((measurableSet_lt measurable_const ht).inter
      (measurableSet_le ht measurable_const))) measurable_const measurable_const)

lemma plant_meas (u : ℝ) : Measurable (uncurry (plant u)) := by
  change Measurable (fun w : Code × AxisZ => plant u w.1 w.2)
  simp only [plant_count]
  have hi (e : Bool) (z : Tag) (s : Time) :
      Measurable (fun w : Code × AxisZ => increment (u,0) w.1 e z s) :=
    (point_increment_meas u e z s).comp measurable_fst
  refine Measurable.prodMk (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
    (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
  · have hm : Measurable (fun w : Code × AxisZ => w.2.1 z s) := measurable_snd.fst.eval.eval
    exact hm.add (hi true z s)
  · have hm : Measurable (fun w : Code × AxisZ => w.2.2 z s) := measurable_snd.snd.eval.eval
    exact hm.add (hi false z s)

end TetrominoDeposition.Shells.Common
