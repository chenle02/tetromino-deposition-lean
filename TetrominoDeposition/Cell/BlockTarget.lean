/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Cell.RestartTarget
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The clock starts at zero. -/
def initialWindow (t : Time) : Window := ⟨(0,t),bot_le⟩

/-- Pick segments starting at the fixed end of the long path, in the order
they are visited. Output first looks in the last block. Input first looks
in the first. In both cases the offset is the least one attaining the score. -/
def blockGains : (side : EndFixed) → (u : ℝ) → (T : Time) →
    (m : ℕ) → ScoreField → ℤ → Fin m → ℝ
  | _, _, _, 0, _, _ => Fin.elim0
  | .output, u, T, m+1, X, z =>
      let p := laterScores ((m : Time)*T) X z (initialWindow T) .output u
      Fin.cons p.1 (blockGains .output u T m X (z+p.2))
  | .input, u, T, m+1, X, z =>
      let p := X z (initialWindow T) .input u
      Fin.cons p.1 (blockGains .input u T m (laterScores T X) (z+p.2))

/-- Both directions on the line. The joint law of the m gains is
the m-fold product of the law of the one-block score at the origin. -/
def BlockLower.{u} : Prop :=
  (∀ n, good n → exactDepth n → ∀ b side u z,
    let X := scores n b
    let M := fun t => (X z (initialWindow t) side u).1
    Monotone M ∧ ∀ (T : Time) (m : ℕ), (∑ i, blockGains side u T m X z i) ≤ M ((m : Time)*T)) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ (side : EndFixed) (u : ℝ) (z : ℤ) (T : Time) (m : ℕ),
    let X := fun ω => scores (N ω) (B ω)
    let gain := fun ω => (X ω 0 (initialWindow T) side u).1
    HasLaw (fun ω => blockGains side u T m (X ω) z)
      (Measure.pi fun _ : Fin m => P.map gain) P

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The score with one end fixed at z over (0,t]. -/
def scoreFromZero (N : Ω → Counts) (B : Ω → Marks) (side : EndFixed) (u : ℝ)
    (z : ℤ) (t : Time) (ω : Ω) : ℝ :=
  lineScore (N ω) (B ω) z (initialWindow t) side u

/-- Supremum at the spatial origin over strictly positive integer durations. -/
def lineSpeed (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (side : EndFixed) (u : ℝ) : ℝ :=
  sSup (range fun m : ℕ =>
    (∫ ω, scoreFromZero N B side u 0 ((m+1 : ℕ) : Time) ω ∂P) / ((m+1 : ℕ) : ℝ))

open scoped Topology in
/-- L:speed-lower on the line. Constants are uniform over sites
and over real durations of at least one, for each fixed direction and tilt. -/
def LineSpeedLower.{u} : Prop :=
  BlockLower.{u} ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts) (B : S → Marks), Inputs μ P N B → ∀ side u,
    let M := scoreFromZero N B side u
    let v := lineSpeed P N B side u
    1 ≤ v ∧ v ≤ 96 * Real.exp 1 * (1 + |u|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ z (t : Time), 1 ≤ t →
        P.real {ω | M z t ω / (t : ℝ) < v - ε} ≤ C * Real.exp (-c * (t : ℝ))) ∧
    ∀ z, (∀ t : Time, Integrable (fun ω => M z t ω / (t : ℝ)) P) ∧
      Tendsto (fun t : Time => ∫ ω, |M z t ω / (t : ℝ) - v| ∂P) atTop (𝓝 0)

end TetrominoDeposition.Cell
