/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.AverageNeighbours

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

abbrev ClockRow := Time → ℕ

/-- Read one discarded site. This makes comparison with the same
discarded site 0 at every index a statement about a single row. -/
def rowEntry (u : ℝ) (r T : Time) (i : ℤ) (k : ℕ) (a : ParentHistory × ClockRow) :
    ℝ≥0∞ :=
  if k ∈ Finset.Ico (a.2 r) (a.2 T) then
    nearLabels u r T a.1 (arrival (fun _ => a.2) 0 T k) i
  else 0

lemma row_entry_test {G : ClockRow → Time} {F : ParentHistory → Time → ℝ≥0∞}
    {b : ParentHistory × ClockRow → Prop} [DecidablePred b]
    (hg : Measurable G) (hf : Measurable fun a : ParentHistory × Time => F a.1 a.2)
    (hm : MeasurableSet {a | b a}) :
    Measurable fun a : ParentHistory × ClockRow => if b a then F a.1 (G a.2) else 0 :=
  Measurable.ite hm (hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))) measurable_const

lemma row_arrival_meas (T : Time) (k : ℕ) :
    Measurable fun a : ClockRow => arrival (fun _ => a) 0 T k := by
  exact Measurable.fun_comp (f:=fun a : ClockRow => fun _ : ℤ => a)
    (measurable_arrival 0 T k) (Measurable.of_eval fun _ => measurable_id)

lemma rowEntry_meas (u : ℝ) (r T : Time) (i : ℤ) (k : ℕ) :
    Measurable (rowEntry u r T i k) := by
  refine row_entry_test (G:=fun a => arrival (fun _ => a) 0 T k)
    (F:=fun p t => nearLabels u r T p t i)
    (b:=fun a => k ∈ Finset.Ico (a.2 r) (a.2 T)) (row_arrival_meas T k)
    (nearLabels_meas u r T i) ?_
  simp only [Finset.mem_Ico,ofPred_and]
  exact (measurableSet_le measurable_snd.eval measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd.eval)

def rowBill (u : ℝ) (r T : Time) (i : ℤ) (a : ParentHistory × ClockRow) :=
  ∑' k, rowEntry u r T i k a

def entryBill (u : ℝ) (r T : Time) (a : ParentHistory × ParentHistory) (z : Slot) :=
  rowEntry u r T z.1 z.2 (a.1,a.2.1.1 z.1)

def fullBill (u : ℝ) (r T : Time) (a : ParentHistory × ParentHistory) :=
  ∑' z, entryBill u r T a z

lemma rowBill_meas (u : ℝ) (r T : Time) (i : ℤ) :
    Measurable (rowBill u r T i) :=
  Measurable.tsum (rowEntry_meas u r T i)

lemma fullBill_meas (u : ℝ) (r T : Time) : Measurable (fullBill u r T) :=
  Measurable.tsum fun z => (rowEntry_meas u r T z.1 z.2).comp
    (measurable_fst.prodMk measurable_snd.fst.fst.eval)

end TetrominoDeposition.Cell
