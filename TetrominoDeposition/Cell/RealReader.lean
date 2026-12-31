/-
Le Chen. Book, Chapter 4, fixing either end of a path. Path and flow conventions from
Graphical.Target.
-/
module

public import TetrominoDeposition.Cell.RealRow
public import TetrominoDeposition.Cell.StableTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

-- Adapt the finite-depth argument of Graphical.Reader to the real row.
variable  {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}
  {H : Ω → Profile ℝ}

lemma trunc_real_measurable (hn : Measurable N) (hb : Measurable B)
    (hh : Measurable H) (s T : Time) (k : ℕ) (x : ℤ) (W : Ω → Set Time)
    (hw : ∀ p : Key, MeasurableSet {ω | stamp (N ω) T p ∈ W ω}) :
    Measurable fun ω => trunc realStep (N ω) (B ω) s T (H ω) k x (W ω) := by
  induction k generalizing x W with
  | zero =>
    simp only [trunc]
    exact hh.eval
  | succ k ih =>
    simp only [trunc]
    refine measurable_pick (latest_measurable hn hb hw x) (fun p => ?_) hh.eval
    refine step_measurable hb.eval (Measurable.of_eval fun c => ?_) hh.eval _
    refine ih (p.1+c) (fun ω => Ioo s (stamp (N ω) T p)) fun q => ?_
    exact (measurableSet_lt measurable_const (stamp_measurable hn T q)).inter
      (measurableSet_lt (stamp_measurable hn T q) (stamp_measurable hn T p))

theorem real_flow_causal : Causal (flow realStep) := by
  intro s T x
  refine ⟨readAt realStep s T x, ?_, fun _ _ _ => rfl⟩
  apply stable_measurable
  · intro k
    refine trunc_real_measurable measurable_fst.fst measurable_fst.snd measurable_snd
      s T k x (fun _ => Ioc s T) ?_
    exact fun p => stamp_measurable measurable_fst.fst T p measurableSet_Ioc
  · exact measurable_snd.eval

end TetrominoDeposition.Cell
