module

public import TetrominoDeposition.Cell.DirectionTarget
public import TetrominoDeposition.Cell.IncomingTilt
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {n : Counts} {m : Marks} {t : Time} {x y q : ℤ} {h : ℝ}

/-- The tilted score with the origin of the affine function at zero. -/
def height (n : Counts) (m : Marks) (t : Time) (h : ℝ) (y : ℤ) : ℝ :=
  lineScore n m y (initialWindow t) .output h + h * y

lemma ht_flow (hn : good n) (m : Marks) (t : Time) (h : ℝ) (y : ℤ) :
    height n m t h y = flow realStep n m 0 (fun x => h * x) t y := by
  rw [height, ← affine_height hn, sub_add_cancel]

@[simp] lemma ht_zero (n : Counts) (m : Marks) (t : Time) (y : ℤ) :
    height n m t 0 y = lineScore n m y (initialWindow t) .output 0 := by simp [height]

@[simp] lemma ht_origin (n : Counts) (m : Marks) (t : Time) (h : ℝ) :
    height n m t h 0 = lineScore n m 0 (initialWindow t) .output h := by simp [height]

lemma ht_winner (hn : good n) (m : Marks) (t : Time) (h : ℝ) (y : ℤ) :
    ∃ x q : ℤ, q ∈ weightsAt n m 0 t x y ∧ (q:ℝ) + h*x = height n m t h y := by
  obtain ⟨x,q,hq,he⟩ := winner (s := 0) hn (bot_le : (0:Time) ≤ t) m (fun x => h*x) y
  exact ⟨x,q,((passage_coe hn bot_le).mp hq).1, by rw [ht_flow hn,he,add_comm]⟩

lemma ht_offer (hn : good n) (hw : q ∈ weightsAt n m 0 t x y) (h : ℝ) :
    (q:ℝ) + h*x ≤ height n m t h y := by
  obtain ⟨l,hl⟩ := hw
  rw [ht_flow hn,add_comm]
  exact (profile_max hn (fun x => h * x)).2 ⟨(l,x,q),hl,rfl⟩

lemma flat_offer (hn : good n) (hw : q ∈ weightsAt n m 0 t x y) :
    (q:ℝ) ≤ height n m t 0 y := by simpa only [zero_mul,add_zero] using ht_offer hn hw 0

lemma flat_winner (hn : good n) (m : Marks) (t : Time) (y : ℤ) :
    ∃ x q : ℤ, q ∈ weightsAt n m 0 t x y ∧ (q:ℝ) = height n m t 0 y := by
  simpa only [zero_mul,add_zero] using ht_winner hn m t 0 y

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

lemma real_mono_ae {s u : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ u) :
    P.real s ≤ P.real u :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma score_int (hp : MarkedClocks α P N M) (y : ℤ) (t : Time) (h : ℝ) :
    Integrable (scoreFromZero N (marks ∘ M) .output h y t) P :=
  (lineScore_mean (cell_inputs hp) y (initialWindow t) .output h).1

end TetrominoDeposition.Cell.Direction
