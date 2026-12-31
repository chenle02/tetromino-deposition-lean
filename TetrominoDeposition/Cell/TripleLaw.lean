/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.GapTickets
public import TetrominoDeposition.Cell.JointRows
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

instance (α β δ : unitInterval) : IsProbabilityMeasure (threeLaw α β δ) := by
  unfold threeLaw
  infer_instance

lemma markTriple_meas (z : Slot) : Measurable (markTriple z) :=
  (measurable_fst.fst.eval.prodMk measurable_fst.snd.eval).prodMk measurable_snd.eval

def tripleLaw (α β δ : unitInterval) : Measure MarkTriple :=
  ((bernoulliMeasure true false α).prod (bernoulliMeasure true false β)).prod
    (bernoulliMeasure true false δ)

lemma triple_law (α β δ : unitInterval) (z : Slot) :
    MeasurePreserving (markTriple z) (threeLaw α β δ) (tripleLaw α β δ) :=
  ((coin_eval α z).prod (coin_eval β z)).prod (coin_eval δ z)

def pairsAt (b : Bits × Bits) : Slot → Bool × Bool := fun z => (b.1 z,b.2 z)

lemma pairsAt_meas : Measurable pairsAt :=
  Measurable.of_eval fun _ => measurable_fst.eval.prodMk measurable_snd.eval

lemma pairsAt_independent (α β : unitInterval) :
    iIndepFun (fun i b => pairsAt b i) ((coinLaw α).prod (coinLaw β)) := by
  let Q := (coinLaw α).prod (coinLaw β)
  have h₁ : MeasurePreserving Prod.fst Q (coinLaw α) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd Q (coinLaw β) := measurePreserving_snd
  exact join_rows measurable_fst measurable_snd
    (pull_indep h₁ (fun i => measurable_pi_apply i) (coin_iid α))
    (pull_indep h₂ (fun i => measurable_pi_apply i) (coin_iid β))
    (indepFun_prod measurable_id measurable_id)

lemma markTriple_independent (α β δ : unitInterval) :
    iIndepFun markTriple (threeLaw α β δ) := by
  have h₁ : MeasurePreserving Prod.fst (threeLaw α β δ) ((coinLaw α).prod (coinLaw β)) :=
    measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (threeLaw α β δ) (coinLaw δ) := measurePreserving_snd
  exact join_rows (pairsAt_meas.comp measurable_fst) measurable_snd
    (pull_indep h₁ (fun _ => pairsAt_meas.eval) (pairsAt_independent α β))
    (pull_indep h₂ (fun i => measurable_pi_apply i) (coin_iid δ))
    (indepFun_prod pairsAt_meas measurable_id)

end TetrominoDeposition.Cell
