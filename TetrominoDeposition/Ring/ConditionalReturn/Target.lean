/-
Le Chen. A confined return and one height on the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

/-- Integer rewards of returns to the same lift x. The visited set
includes the output, every intermediate lift and the terminal input. -/
def Returns.confinedWeights {L : ℕ} (w : List (Letter L)) (x : ℤ) (r : ℝ) : Set ℤ :=
  {k | ∃ V, traceRing w x x k V ∧ ∀ y ∈ V, |(y:ℝ) - x| ≤ r}

/-- L:rc-return conditional on the inputs of L:rc-join at D = 1.
The duration s is in the early range B(s)² ≤ L. Start flat at the
lower cut of the window. The maximum in Q is attained, even on the
empty word. The height uses all paths and has no confinement. -/
def ConditionalReturn.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ C p q : ℝ, 0 < C → 0 < p → 1 ≤ q →
    ∃ K : ℝ, 0 < K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.fullJoin P N M v B 1 C p →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ t u : Time, t ≤ u →
          let s := (u:ℝ) - t
          let b := B s
          t₀ ≤ s → b^2 ≤ (L:ℝ) → ∀ x : ℤ,
            let w := fun ω => (word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)
            let scores := fun ω => Returns.confinedWeights (w ω) x (b^2/16)
            let Q := fun ω => sSup (scores ω)
            let H := fun ω => run (w ω) 0 (x : ZMod L)
            let X := fun ω => max (v*s - (Q ω:ℝ)) 0
            let Y := fun ω => H ω - v*s
            let e := ENNReal.ofReal q
            (∀ ω, IsGreatest (scores ω) (Q ω)) ∧ Measurable Q ∧ Measurable H ∧
              MemLp X e P ∧ MemLp Y e P ∧ lpNorm X e P + lpNorm Y e P ≤ K*b

end TetrominoDeposition.Ring
