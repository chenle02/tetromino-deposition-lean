/-
Le Chen. Statements only: the change of law for one cut, with the count
of the choices of slab and centre. Book, Chapter 19, the first item of the proof of
L:mix-space (mest{4}): the clocks in one slab below the cut are drawn again; a fixed slab with
a fixed centre keeps the law, the cut is unchanged, and the choices are counted from the cut.
-/
module

public import TetrominoDeposition.Mix.SurgeryTarget
public import TetrominoDeposition.Mix.TouchTarget
public import TetrominoDeposition.Mix.LocalTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)

/-- Replacing a fixed box keeps the law. On two independent copies of a diagram there is a diagram
with the same fraction and the same joint law of clocks and marks, whose sticky clocks and noise are
those of the first copy with the box Z × (A,B] taken from the second. `BoxSwap` only gives a noise
of the same kind; the count below needs the same law. -/
def SwapLaw.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (Z : Set ℤ) (A B : Time), A ≤ B →
    ∃ Y : Diagram (S × S), Y.α = X.α ∧ Y.law = X.law.prod X.law ∧
      Y.law.map (fun p => (Y.N p, Y.B p)) = X.law.map (fun ω => (X.N ω, X.B ω)) ∧
      ∀ᵐ p ∂(X.law.prod X.law),
        eClocks Y p = swapCounts Z A B (eClocks X p.1) (eClocks X p.2) ∧
        sNoise Y p = swapNoise Z A B (sNoise X p.1) (sNoise X p.2)

/-- One choice: the ages of the slab, its centre counted from the cut, and its half-width. -/
structure SlabChoice where
  low : Time
  high : Time
  shift : ℤ
  width : ℝ

/-- The sites of the choice c when the change of colour is at k. -/
def SlabChoice.sites (c : SlabChoice) (k : ℤ) : Set ℤ :=
  {z | |(z:ℝ) - ((k + c.shift : ℤ) : ℝ)| ≤ c.width}

/-- Contact at the cut r in path form, and none at a cut with between 0 and r - R of time left. This
is `lastTouches` read on the sticky layer. -/
def LastPath (d : ℝ) (n : Counts) (w : Noise) (T r : Time) (m : ℕ) (p h R : ℝ) : Prop :=
  PathContact d n w T r m p h ∧
    ∀ u : Time, 0 < u → (u:ℝ) < r - R → ¬ PathContact d n w T u m p h

/-- The new clocks in the slab c, taken from ω', make r one of the last cuts with contact for some
whole allowance j < J. The centre is counted from the old cut, that of ω. -/
def SlabWins {S : Type*} [MeasurableSpace S] (X : Diagram S) (T r : Time) (m : ℕ) (a : ℤ) (J : ℕ)
    (R : ℝ) (c : SlabChoice) (ω ω' : S) : Prop :=
  let Z := c.sites (pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a))
  ∃ j < J, LastPath X.d (swapCounts Z c.low c.high (eClocks X ω) (eClocks X ω'))
    (swapNoise Z c.low c.high (sNoise X ω) (sNoise X ω')) T r m (X.d * a) j R

/-- **The change of law for one cut, with the count of choices.** Suppose that almost every point of
G has a choice in the finite set C, with its slab below the cut, whose new clocks win with chance at
least ε. The choice may depend on the point in any way. Then the chance of G, times ε, is at most
the number of choices times the chance that the cut is one of the last ones for some j < J. Nothing
is lost for the position of the cut. No constant occurs, and G need not be measurable. -/
def CutSwapCount.{v} : Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : Time), 0 < r → r < T →
    ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (C : Finset SlabChoice) (J : ℕ) (R : ℝ) (ε : ℝ≥0∞) (G : Set S),
      (∀ᵐ ω ∂X.law, ω ∈ G → ∃ c ∈ C, c.low ≤ c.high ∧ c.high ≤ r ∧
        ε ≤ X.law {ω' | SlabWins X T r m a J R c ω ω'}) →
      ε * X.law G ≤ C.card * ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a j R)

end TetrominoDeposition.Mix
