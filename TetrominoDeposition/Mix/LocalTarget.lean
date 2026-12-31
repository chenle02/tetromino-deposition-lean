/-
Le Chen. Statements only: which clocks and which noise the test of
`RedrawBound` reads, the test given other clocks, and the replacement of a box. Book, Chapter
19 (last part of L:mix-redraw) and the start of L:mix-a14.
-/
module

public import TetrominoDeposition.Mix.RedrawTarget
public import TetrominoDeposition.Mix.CentredNoise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)

/-- The test inside `RedrawBound`. -/
def RedrawTest (R : ℝ) (A B : Time) (Y : Finset ℤ) (n : Counts) (w : Noise) : Prop :=
  ∀ x ∈ Y, ∀ t ∈ Icc A B, ∀ a ∈ Icc A t,
    ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ), NoiseRoute 0 n w a e t x c y q →
      (c.length : ℝ) ≤ 30 * R ∧ |(y : ℝ) - x| ≤ 30 * R ∧ |q| ≤ 20 * R

/-- The sites the test may read. -/
def nearSites (R : ℝ) (Y : Finset ℤ) : Set ℤ := {z | ∃ y ∈ Y, |(z : ℝ) - y| ≤ 30 * R + 1}

/-- Two inputs with the same rings and the same increments of the noise during [A,B] on the
sites Z. The last clause is needed because the test also starts just before the age A. -/
def SameInBox (Z : Set ℤ) (A B : Time) (n m : Counts) (w u : Noise) : Prop :=
  ∀ z ∈ Z, (∀ t ∈ Icc A B, n z t + m z A = m z t + n z A ∧ w z t - w z A = u z t - u z A) ∧
    leftLim (w z) A - w z A = leftLim (u z) A - u z A

/-- The test reads only the sites at distance at most 30R+1 from Y. -/
def RedrawLocal : Prop :=
  ∀ (R : ℝ) (A B : Time) (Y : Finset ℤ), 1 ≤ R → A ≤ B →
    ∀ (n m : Counts) (w u : Noise), good n → good m → (∀ i, IsCadlag (w i)) →
      (∀ i, IsCadlag (u i)) → SameInBox (nearSites R Y) A B n m w u →
      (RedrawTest R A B Y n w ↔ RedrawTest R A B Y m u)

/-- The nearest time in [A,B]. -/
def clampTime (A B t : Time) : Time := min (max A t) B

/-- What the box shows: the rings and the increments of the noise during [A,B] on Z. -/
def boxInput {Ω : Type*} (N : Ω → Counts) (W : Ω → Noise) (Z : Set ℤ) (A B : Time) (ω : Ω)
    (z : Z) (t : Time) : ℕ × ℝ :=
  (N ω z (clampTime A B t) - N ω z A, W ω z (clampTime A B t) - W ω z A)

/-- The bound given other information: earlier clocks, later clocks or clocks at other sites.
The information F has only to be independent of the box. -/
def RedrawGiven.{v} : Prop :=
  ∀ (Ω : Type v) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : Ω → Noise), StickyNoise P N W →
    ∀ (R : ℝ) (A B : Time) (Y : Finset ℤ), 1 ≤ R → A ≤ B → (B : ℝ) - A ≤ 2 * R →
      ∀ F : MeasurableSpace Ω, F ≤ mΩ →
        Indep F (MeasurableSpace.comap (boxInput N W (nearSites R Y) A B) inferInstance) P →
        ∀ E, MeasurableSet[F] E →
          P.real (E ∩ {ω | ¬ RedrawTest R A B Y (N ω) (W ω)}) ≤
            P.real E * (3 * Y.card * Real.exp (-3 * R))

/-- The first clocks, with the rings of the second in the box. -/
def swapCounts (Z : Set ℤ) (A B : Time) (n m : Counts) : Counts := by
  classical
  exact fun z t => if z ∈ Z then
    n z t + (m z (clampTime A B t) - m z A) - (n z (clampTime A B t) - n z A) else n z t

/-- The first noise, with the increments of the second in the box. -/
def swapNoise (Z : Set ℤ) (A B : Time) (w u : Noise) : Noise := by
  classical
  exact fun z t => if z ∈ Z then
    w z t + (u z (clampTime A B t) - u z A) - (w z (clampTime A B t) - w z A) else w z t

/-- Replacing a fixed box by an independent copy gives a noise of the same kind. -/
def BoxSwap.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N M : Ω → Counts) (W U : Ω → Noise),
    IndepFun (fun ω => (N ω, W ω)) (fun ω => (M ω, U ω)) P →
    ∀ (Z : Set ℤ) (A B : Time), A ≤ B →
      (StickyNoise P N W → StickyNoise P M U →
        StickyNoise P (fun ω => swapCounts Z A B (N ω) (M ω))
          (fun ω => swapNoise Z A B (W ω) (U ω))) ∧
      ∀ v : ℝ, CentredNoise v P N W → CentredNoise v P M U →
        CentredNoise v P (fun ω => swapCounts Z A B (N ω) (M ω))
          (fun ω => swapNoise Z A B (W ω) (U ω))

end TetrominoDeposition.Mix
