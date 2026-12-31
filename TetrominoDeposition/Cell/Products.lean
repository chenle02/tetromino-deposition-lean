module

public import TetrominoDeposition.Cell.Observe
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}
  {N : S → Counts} {M : T → Counts} {B : S → Bits} {D : T → Bits} {α : unitInterval}

/-- Equality of the product laws on unrelated probability spaces. -/
lemma independent_family {ι E : Type*} [MeasurableSpace E] {X : ι → S → E} {Y : ι → T → E}
    (hx : iIndepFun X P) (hy : iIndepFun Y Q)
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (eq : ∀ i, P.map (X i) = Q.map (Y i)) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q := by
  refine ⟨(Measurable.of_eval mx).aemeasurable, (Measurable.of_eval my).aemeasurable, ?_⟩
  rw [hx.map_fun_eq_infinitePi_map mx, hy.map_fun_eq_infinitePi_map my]
  exact congrArg Measure.infinitePi (funext eq)

lemma step_law (hc : RateOne P N) (i : ℤ) {t : ℕ → Time} (ht : Monotone t) (k : ℕ) :
    P.map (fun ω => increments t (N ω i) k) = poissonMeasure (t (k+1) - t k) :=
  (hc.2.2.2.2 i _ _ (ht (Nat.le_succ k))).map_eq

lemma increments_law (hn : RateOne P N) (hm : RateOne Q M) (i j : ℤ)
    {t : ℕ → Time} (ht : Monotone t) :
    IdentDistrib (fun ω => increments t (N ω i)) (fun ω => increments t (M ω j)) P Q := by
  refine independent_family ((hn.2.2.2.1 i).nat ht) ((hm.2.2.2.1 j).nat ht)
    (fun _ => hn.1.eval.eval.sub hn.1.eval.eval)
    (fun _ => hm.1.eval.eval.sub hm.1.eval.eval) ?_
  exact fun k => (step_law hn i ht k).trans (step_law hm j ht k).symm

end TetrominoDeposition.Cell
