/-
Le Chen. Recover each incoming weight with two countable tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderTarget
public import TetrominoDeposition.Cell.ProbeChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

/-- Test successive thresholds on the initial window. -/
def exactWeight (n : ℕ) (i : ℤ) (x : Counts × Marks) (q : ℤ) : Prop :=
  let w : Cell.Window := ⟨(0, n), bot_le⟩
  Cell.probe w i 0 q x ∧ ¬ Cell.probe w i 0 (q + 1) x

lemma exactWeight_iff {N : Counts} (h : good N) (b : Marks) (n : ℕ) (i q : ℤ) :
    exactWeight n i (N, b) q ↔ Cell.passage N b 0 n i 0 = ↑q :=
  Cell.exact_probe (w := ⟨(0, n), bot_le⟩) h

/-- On records without a unique success use the unreachable entry. -/
def reader (v : ℝ) (n : ℕ) (x : Counts × Marks) : Offers.Row :=
  fun i => pick (exactWeight n i x) (fun q => (true, (q : ℝ) - n * v)) (false, 0)

lemma reader_spec (v : ℝ) : ReadsPassage v (reader v) := by
  constructor
  · intro n
    refine Measurable.of_eval fun i => ?_
    let w : Cell.Window := ⟨(0, n), bot_le⟩
    exact measurable_pick (p := exactWeight n i)
      (f := fun _ q => (true, (q : ℝ) - n * v)) (a := fun _ => (false, 0))
      (fun q => (Cell.probe_meas w i 0 q).inter (Cell.probe_meas w i 0 (q + 1)).compl)
      (fun _ => measurable_const) measurable_const
  intro n N h b i
  constructor
  · intro hb
    apply pick_default
    intro q hq
    exact WithBot.coe_ne_bot (((exactWeight_iff h b n i q).mp hq).symm.trans hb)
  · intro q hq
    refine pick_eq _ _ (i := q) ⟨(exactWeight_iff h b n i q).mpr hq, ?_⟩
    exact fun j hj => WithBot.coe_inj.mp (((exactWeight_iff h b n i j).mp hj).symm.trans hq)

end TetrominoDeposition.Endgame.Triple.Incoming
