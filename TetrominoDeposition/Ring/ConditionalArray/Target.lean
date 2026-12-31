/-
Le Chen. Passage maxima, connections and range on a ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Ring.SearchTarget
public import TetrominoDeposition.Ring.SpreadTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

namespace Passages

variable {L : ℕ} [NeZero L]

/-- Book Q(x,y) starts backwards at x, so the physical input y comes
first in passage. A missing connection has zero positive excess. -/
def excess (w : List (Letter L)) (h : ℝ) : ℝ :=
  peak fun x => peak fun y =>
    WithBot.recBotCoe (motive := fun _ => ℝ) 0 (fun k : ℤ => max ((k:ℝ) - h) 0)
      (passage w y x)

/-- Every diagonal is finite by staying. These are unrestricted
returns to the residue, including paths that wind around the ring. -/
def deficit (w : List (Letter L)) (h : ℝ) : ℝ :=
  peak fun x => max (h - (((passage w x x).unbotD 0 : ℤ) : ℝ)) 0

/-- Both maxima use the same word. They may choose different sites. -/
def cost (w : List (Letter L)) (h : ℝ) : ℝ := excess w h + deficit w h

/-- One event for every ordered pair. A missing passage fails the test. -/
def allPairs (w : List (Letter L)) (h E : ℝ) : Prop :=
  ∀ x y : ZMod L, ∃ k : ℤ, passage w y x = ↑k ∧ |(k:ℝ) - h| ≤ E

/-- The flat start is at the beginning of this word. -/
def flatRange (w : List (Letter L)) : ℝ := peak (run w 0) - low (run w 0)

end Passages

/-- L:rc-array and L:rc-range conditional on the first ratios, the
strict upper power ratio, the full penalty and the line join at D = 3.
Use every match B(T)² = L above the cutoff. The moment estimates
are uniform in the duration. The two all-pairs events use the same
scale B(T), duration and error constant on the original and doubled words. -/
def ConditionalArray.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a b R F c : ℝ), Box.firstRatios B t₀ a R →
      a < b → b < 1/2 → (∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b) →
      0 < F → 0 < c → ∀ C p : ℝ, 0 < C → 0 < p →
      (∀ q : ℝ, 1 ≤ q → ∃ (L₀ : ℕ) (K : ℝ), 6 ≤ L₀ ∧ 0 < K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ t u : Time, t ≤ u →
            let s := (u:ℝ) - t
            let w := fun ω => (word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)
            let X := fun ω => Passages.cost (w ω) (v*s)
            let Y := fun ω => Passages.flatRange (w ω)
            let e := ENNReal.ofReal q
            (s ≤ T → Measurable X ∧ MemLp X e P ∧ lpNorm X e P ≤ K * B T) ∧
              Measurable Y ∧ MemLp Y e P ∧ lpNorm Y e P ≤ K * B T) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (L₀ : ℕ) (K : ℝ), 6 ≤ L₀ ∧ 0 < K ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          let v := Cell.velocity P N (Cell.marks ∘ M) 0
          Box.fullPenalty P N M v B t₀ F c → Box.fullJoin P N M v B 3 C p →
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L:ℝ) →
          ∀ t u : Time, t ≤ u →
            let s := (u:ℝ) - t
            T/2 ≤ s → s ≤ T →
            let w := fun ω => (word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)
            let G := {ω | Passages.allPairs (w ω) (v*s) (K * B T)}
            let H := {ω | Passages.allPairs (doubled (w ω)) (v*s) (K * B T)}
            MeasurableSet G ∧ MeasurableSet H ∧ 1 - ε ≤ P.real G ∧ 1 - ε ≤ P.real H)

end TetrominoDeposition.Ring
