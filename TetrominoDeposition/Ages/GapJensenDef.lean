/-
Le Chen. Dyadic increments of the pinned profile and their convex energy. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Stationary
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

def gapIncrement (b : ℝ) (n : ℕ) (i : ℤ) (P : Profile ℝ) : ℝ :=
  (P (i+2^n) - P i)/(b*2^n)

def gapSlope (b : ℝ) (n : ℕ) (P : Profile ℝ) : ℝ :=
  P (2^n)/(b*2^n)

def gapRoot (x : ℝ) : ℝ := Real.sqrt (1+x^2)

def gapEnergy (ν : Measure (Profile ℝ)) (b : ℝ) (n : ℕ) : ℝ :=
  ∫ P, gapRoot (gapSlope b n P) ∂ν

def gapAverage (x y : ℝ) : ℝ := (gapRoot x + gapRoot y)/2

def gapDefect (x y : ℝ) : ℝ := gapAverage x y - gapRoot ((x+y)/2)

lemma gap_increment_shift (b : ℝ) (n : ℕ) (i : ℤ) (P : Profile ℝ) :
    gapSlope b n (repin (shift i P)) = gapIncrement b n i P := by
  simp only [gapSlope,gapIncrement,repin,shift,zero_add,add_comm ((2:ℤ)^n) i]

lemma gap_increment_double (b : ℝ) (n : ℕ) (i : ℤ) (P : Profile ℝ) :
    gapIncrement b (n+1) i P = (gapIncrement b n i P + gapIncrement b n (i+2^n) P)/2 := by
  unfold gapIncrement
  rw [pow_succ (2:ℤ),mul_two,← add_assoc,pow_succ (2:ℝ),← mul_assoc,div_mul_eq_div_div,
    ← add_div]
  ring

end TetrominoDeposition.Ages.Diagram
