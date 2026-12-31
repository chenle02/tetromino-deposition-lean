/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.Prepend
public import TetrominoDeposition.Cell.FutureRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma read_site {E : Type*} [MeasurableSpace E] {m : ℕ}
    {f : E → ℤ → Gains m} (h : ∀ z, Measurable (fun e => f e z)) :
    Measurable (fun x : E × ℤ => f x.1 x.2) := measurable_from_prod_countable_left h

lemma block_meas (side : EndFixed) (u : ℝ) (T : Time) (m : ℕ) (z : ℤ) :
    Measurable (fun X => blockGains side u T m X z) := by
  induction m generalizing z with
  | zero =>
    simp only [blockGains]
    exact measurable_const
  | succ m ih =>
    cases side
    · let f := fun X => laterScores (m*T) X z (initialWindow T) .output u
      have mf : Measurable f := (later_meas _).eval.eval.eval.eval
      have r := read_site (f := blockGains .output u T m) ih
      exact (prepend_meas m).comp (mf.fst.prodMk
        (r.comp (measurable_id.prodMk (measurable_const.add mf.snd))))
    · let f := fun X : ScoreField => X z (initialWindow T) .input u
      have mf : Measurable f := by unfold f; fun_prop
      have r := read_site (f := blockGains .input u T m) ih
      exact (prepend_meas m).comp (mf.fst.prodMk
        (r.comp ((later_meas T).prodMk (measurable_const.add mf.snd))))

def historyField (a : Time) (x : History a) : ScoreField :=
  fun z v => if h : v.val.2 ≤ a then x z ⟨v,h⟩ else 0

lemma history_meas (a : Time) : Measurable (historyField a) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun v => ?_
  unfold historyField
  split
  · exact (measurable_pi_apply z).eval
  · exact measurable_const

end TetrominoDeposition.Cell
