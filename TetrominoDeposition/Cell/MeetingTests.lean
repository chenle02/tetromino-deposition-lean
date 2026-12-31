/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.RepeatTailClosure
public import TetrominoDeposition.Cell.SeparationMass
public import TetrominoDeposition.Cell.IncomingTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

lemma line_meas (u : ℝ) (T : Time) (i : ℤ) :
    Measurable fun p => lineValue u p T i := by
  obtain ⟨f,hf,he⟩ := real_flow_causal 0 T i
  simp only [lineValue,he]
  exact hf.comp (((measurable_stopped T).comp
    (measurable_fst.fst.prodMk (marks_meas.comp measurable_fst.snd))).prodMk measurable_const)

def offBand (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :=
  {p | lineValue u p T i - u*(i:ℝ) ∉ Icc a (a+b)}

def halfCut (r T : Time) : Time := (r+T)/2

def noRecent (r T : Time) (i : ℤ) :=
  {p : ParentHistory | p.1.1 i T - p.1.1 i (halfCut r T) = 0}

lemma offBand_meas (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :
    MeasurableSet (offBand u T a b i) :=
  (((line_meas u T i).sub measurable_const) measurableSet_Icc).compl

lemma noRecent_meas (r T : Time) (i : ℤ) : MeasurableSet (noRecent r T i) :=
  by
    have h (t : Time) : Measurable fun p : ParentHistory => p.1.1 i t :=
      measurable_fst.fst.eval.eval
    exact measurableSet_eq_fun ((h T).sub (h (halfCut r T))) measurable_const

lemma offBand_zero (u : ℝ) (T : Time) (a b : ℝ) (p : ParentHistory) :
    p ∈ offBand u T a b 0 ↔ lineValue u p T 0 ∉ Icc a (a+b) := by
  simp [offBand]

lemma offBand_shift (h : MarkedClocks α P N B) (R : Ω → Bits)
    (u : ℝ) (T : Time) (a b : ℝ) (i : ℤ) :
    ∀ᵐ ω ∂P, parentRecord N B R ω ∈ offBand u T a b i ↔
      moveHistory i (parentRecord N B R ω) ∈ offBand u T a b 0 := by
  filter_upwards [search_event h.1,search_event (shifted_inputs h i).1] with ω hx hy
  have he := scores_shift hx.1 hx.2 (marks (B ω)) i
  rw [scores_eq hy.1 hy.2] at he
  have eq : lineScore (shift i (N ω)) (shiftMarks i (marks (B ω))) 0 (initialWindow T) .output u =
      lineScore (N ω) (marks (B ω)) i (initialWindow T) .output u := by
    simpa only [shift,scores,zero_add] using congrArg
      (fun f : ScoreField => (f 0 (initialWindow T) .output u).1) he
  change (flow realStep (N ω) (marks (B ω)) 0 (fun x => u*x) T i - u*i ∉ Icc a (a+b)) ↔
    flow realStep (shift i (N ω)) (shiftMarks i (marks (B ω))) 0 (fun x => u*x) T 0 -
      u*((0:ℤ):ℝ) ∉ Icc a (a+b)
  rw [affine_height hx.1,affine_height hy.1,eq]

end TetrominoDeposition.Cell
