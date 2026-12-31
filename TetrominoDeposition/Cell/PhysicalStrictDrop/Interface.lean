/-
Le Chen. Penalized objective and local readers for B12. Book, Chapter 16 (E:tt-change-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDropTarget

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TetrominoDeposition.Cell.PhysicalStrictDrop
open Graphical

abbrev Reader := Time → ℝ → Counts × Marks → ℝ

def objective (t : Time) (v b p l : ℝ) (x y q : ℤ) : ℝ :=
  ((q : ℝ) - (t : ℝ) * v) / b + p * (((x : ℝ) - y) / b ^ 2 - 1) +
    l * |((x : ℝ) - y) / b ^ 2 - 1|

def values (n : Counts) (a : Marks) (w t : Time) (v b ζ p l z : ℝ) : Set ℝ :=
  {u | ∃ x y q : ℤ, q ∈ weightsAt n a w (w + t) x y ∧
    |(y : ℝ) - z| ≤ ζ * b ^ 2 ∧ u = objective t v b p l x y q}

/-- Read the same maximum from the stopped past or the restarted future. -/
structure Reads (G : Reader) (t : Time) (v b ζ p l : ℝ) : Prop where
  meas : ∀ w z, Measurable (G w z)
  best : ∀ w z n a, good n → IsGreatest (values n a w t v b ζ p l z) (G w z (n,a))
  past : ∀ (w : Time) (z : ℝ), ∃ F : Counts × Marks → ℝ, Measurable F ∧
    ∀ n a, G w z (n,a) = F (stopped n a (w+t))
  future : ∀ w z n a, good n → G w z (n,a) = G 0 z (resumeAt w (n,a))

def Loss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (G : Reader) (θ δ : ℝ) : Prop :=
  ∀ (w : Time) (z : ℝ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * G w z (N ω, marks (M ω)))) ∂P) ≤
      ENNReal.ofReal (1 - δ / 2)

def penalty (θ l ζ : ℝ) (i : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(θ * l * ζ / 3) * |(i : ℝ)|))

def rate (θ δ l ζ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - δ / 2) * ∑' i : ℤ, penalty θ l ζ i

/-- Sum over integer changes in the backward record, starting at centre z.
The next physical slab ends where the present slab starts. -/
def partition (G : Reader) (t : Time) (b θ l ζ : ℝ) (X : Counts × Marks) : ℕ → ℝ → ℝ≥0∞
  | 0, _ => 1
  | j+1, z =>
    ENNReal.ofReal (Real.exp (θ * G (j*t) z X)) *
      ∑' i : ℤ, penalty θ l ζ i * partition G t b θ l ζ X j (z + (1 + ζ * i) * b ^ 2)

end TetrominoDeposition.Cell.PhysicalStrictDrop
