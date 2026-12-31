/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PieceRadius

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
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

def gridTime (s : Time) (i : ℕ) := (i:Time)*s

lemma grid_succ (s : Time) (i : ℕ) : gridTime s (i+1) = gridTime s i+s := by
  simp [gridTime,add_mul]

def gridSet (n : Counts) (m : Marks) (d : Time) (ν : ℝ) (s : Time)
    (sites gains : ℕ → ℤ) (i : ℕ) :=
  piecePositions n m d ν (gridTime s i) (gridTime s (i+1)) (sites i) (sites (i+1)) (gains i)

def gridPoint (d : Time) (ν : ℝ) (s : Time) (sites : ℕ → ℤ) (i : ℕ) :=
  relativeSite d ν (gridTime s i) (sites i)

lemma grid_weight (ho : optimalPieces n m b d s j sites gains) (hi : i < j) :
    gains i ∈ weightsAt n m (gridTime s i) (gridTime s i+s) (sites i) (sites (i+1)) := by
  rw [← grid_succ]
  exact ho.2.1 i hi

lemma grid_first (ho : optimalPieces n m b d s j sites gains) (hi : i < j) (ν : ℝ) :
    gridPoint d ν s sites i ∈ gridSet n m d ν s sites gains i := by
  unfold gridSet
  rw [grid_succ]
  exact first_mem le_self_add (grid_weight ho hi) _ _

lemma grid_end (ho : optimalPieces n m b (gridTime s j) s j sites gains) (ν : ℝ) :
    gridPoint (gridTime s j) ν s sites j = 0 := by
  simp [gridPoint,relativeSite,ho.1]

lemma grid_inside (hi : i < j)
    (hz : ∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ Z) :
    inRange n m d ν Z (gridTime s i) (gridTime s i+s) (sites i) (sites (i+1)) (gains i) := by
  rw [← grid_succ]
  exact hz i hi

end Chord

end TetrominoDeposition.Cell
