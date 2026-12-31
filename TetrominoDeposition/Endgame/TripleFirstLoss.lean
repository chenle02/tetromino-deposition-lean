/-
Le Chen. The omitted height at each site is bounded by its local start loss. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstSample

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {Ω : Type*} {data : LocalData Ω} {d : ℝ} {n : ℕ} {j : ℤ}

def lost (data : LocalData Ω) (d : ℝ) (n : ℕ) (j : ℤ) :=
  data.loss .start n j ((n : ℝ) ^ d * data.width n)

def gap (data : LocalData Ω) (d : ℝ) (n : ℕ) (j : ℤ) (w : Ω × Profile ℝ) : ℝ :=
  data.gain n j w + w.2 j - Offers.best (Offers.cut data.B d n) (rows data n w.1 j) w.2

lemma gap_eq (data : LocalData Ω) (d : ℝ) (n : ℕ) (j : ℤ) (w : Ω × Profile ℝ) :
    gap data d n j w = height (data.N w.1) (data.A w.1) n j w.2 -
      (Offers.best (Offers.cut data.B d n) (rows data n w.1 j) w.2 + n * data.v) := by
  unfold gap LocalData.gain
  push_cast
  ring

lemma abs_gap {w : Ω × Profile ℝ} (h : good (data.N w.1))
    (hj : j ∈ Gaussian.radius (Offers.window data.B d n)) :
    |gap data d n j w| ≤ |lost data d n j w| := by
  have ha : Reads (data.N w.1) (Cell.marks (data.A w.1)) data.v n j (rows data n w.1 j) :=
    array_reads h _ _ _ _
  obtain ⟨hl, hu⟩ := bounds ha h hj w.2
  rw [gap_eq, abs_of_nonneg (sub_nonneg.mpr hu)]
  exact (sub_le_sub_left hl _).trans (le_abs_self _)

def total (data : LocalData Ω) (d : ℝ) (n : ℕ) (w : Ω × Profile ℝ) : ℝ :=
  ∑ j ∈ Gaussian.radius (Offers.window data.B d n), |lost data d n j w|

lemma gap_le_total {w : Ω × Profile ℝ} (h : good (data.N w.1))
    (hj : j ∈ Gaussian.radius (Offers.window data.B d n)) :
    |gap data d n j w| ≤ total data d n w :=
  (abs_gap h hj).trans (Finset.single_le_sum (f := fun i => |lost data d n i w|)
    (fun _ _ => abs_nonneg _) hj)

end TetrominoDeposition.Endgame.Triple.FirstInterval
