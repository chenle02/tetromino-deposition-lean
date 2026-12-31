/-
Le Chen. S6 insertion. Both count increments with varying time and site origins. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Draws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

open Graphical (Time)

lemma inc_joint (e : Bool) (z : Tag) (s : Time) :
    Measurable (fun w : Origin × Code => increment w.1 w.2 e z s) := by
  let T := fun (w : Origin × Code) (i : ℕ) =>
    let t := w.1.1 + (w.2.2 i).1
    if e then t else -t
  let H := fun (w : Origin × Code) (i : ℕ) =>
    (w.1.2 + (w.2.2 i).2.1,(w.2.2 i).2.2) = z ∧
      0 < T w i ∧ T w i ≤ (s:ℝ)
  have hh (i : ℕ) : MeasurableSet {w | H w i} := by
    have hp : Measurable (fun w : Origin × Code => w.2.2 i) := measurable_snd.snd.eval
    have ht : Measurable (fun w => T w i) := by
      have h := measurable_fst.fst.add hp.fst
      cases e
      · exact h.neg
      · exact h
    exact (measurableSet_eq_fun ((measurable_fst.snd.add hp.snd.fst).prodMk hp.snd.snd)
      measurable_const).inter ((measurableSet_lt measurable_const ht).inter
      (measurableSet_le ht measurable_const))
  classical
  have hm (n : ℕ) : Measurable (fun w : Origin × Code =>
      (∑ i ∈ Finset.range n, if H w i then (1:ℤ) else 0)) :=
    Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hh i) measurable_const measurable_const
  let g := fun p : ℕ × Origin × Code =>
    (∑ i ∈ Finset.range p.1, if H p.2 i then (1:ℤ) else 0)
  have hg : Measurable g := measurable_from_prod_countable_right hm
  have he (w : Origin × Code) : increment w.1 w.2 e z s = g (w.2.1,w) := by
    cases e <;> simp [increment,g,H,T]
  simp_rw [he]
  exact hg.comp (measurable_snd.fst.prodMk measurable_id)

lemma update_meas {I : Type} (J : Finset I) :
    Measurable (fun w : (I → Origin) × AxisZ × (I → Code) => update w.1 J w.2.1 w.2.2) := by
  have hi (e : Bool) (z : Tag) (s : Time) :
      Measurable (fun w : (I → Origin) × AxisZ × (I → Code) =>
        ∑ i ∈ J, increment (w.1 i) (w.2.2 i) e z s) :=
    Finset.measurable_fun_sum _ fun i _ => by
      have ho : Measurable (fun w : (I → Origin) × AxisZ × (I → Code) => w.1 i) :=
        measurable_fst.eval
      have hd : Measurable (fun w : (I → Origin) × AxisZ × (I → Code) => w.2.2 i) :=
        measurable_snd.snd.eval
      exact (inc_joint e z s).comp (ho.prodMk hd)
  refine Measurable.prodMk (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
    (Measurable.of_eval fun z => Measurable.of_eval fun s => ?_)
  · have hm : Measurable (fun w : (I → Origin) × AxisZ × (I → Code) => w.2.1.1 z s) :=
      measurable_snd.fst.fst.eval.eval
    exact hm.add (hi true z s)
  · have hm : Measurable (fun w : (I → Origin) × AxisZ × (I → Code) => w.2.1.2 z s) :=
      measurable_snd.fst.snd.eval.eval
    exact hm.add (hi false z s)

end TetrominoDeposition.Shells.Insertion
