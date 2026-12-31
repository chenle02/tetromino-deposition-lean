/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.FirstSiteTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

def highOutputs (N : Ω → Counts) (M : Ω → Bits) (t s : Time) (w : ℝ)
    (G : ℤ → Prop) (c : ℝ) :=
  {ω | ∃ z, G z ∧ c < lineScore (N ω) (marks (M ω)) z (spanWindow t s) .output w}

def highSite (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) (z : ℤ) : Set Catalogue :=
  {r | G z ∧ c < (readScores r z (spanWindow t s) .output w).1}

lemma high_site_meas (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) (z : ℤ) :
    MeasurableSet (highSite t s w G c z) := by
  have hm : Measurable (fun S : ScoreField => (S z (spanWindow t s) .output w).1) := by
    fun_prop
  exact (test_const (G z)).inter (measurableSet_lt measurable_const (hm.comp scores_meas))

lemma high_site_iff (hn : good n) (hd : exactDepth n) (m : Marks)
    (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) (z : ℤ) :
    atCut (t+s) (n,m) ∈ highSite t s w G c z ↔
      G z ∧ c < lineScore n m z (spanWindow t s) .output w := by
  have h := congrArg (fun Z : History (t+s) =>
    (Z z ⟨spanWindow t s,le_rfl⟩ .output w).1) (past_read hn hd m (t+s))
  have he : (readScores (atCut (t+s) (n,m)) z (spanWindow t s) .output w).1 =
      lineScore n m z (spanWindow t s) .output w := h
  simp only [highSite,mem_ofPred_eq,he]

lemma high_outputs_meas (hc : MarkedClocks α P N M)
    (t s : Time) (w : ℝ) (G : ℤ → Prop) (c : ℝ) :
    NullMeasurableSet (highOutputs N M t s w G c) P := by
  have hA := test_exists (p:=fun r z => r ∈ highSite t s w G c z) (high_site_meas t s w G c)
  refine ((((atCut_meas (t+s)).comp (record_meas (cell_inputs hc))) hA).nullMeasurableSet.congr ?_)
  filter_upwards [search_event hc.1] with ω h
  exact exists_congr (high_site_iff h.1 h.2 (marks (M ω)) t s w G c)

end Chord

end TetrominoDeposition.Cell
