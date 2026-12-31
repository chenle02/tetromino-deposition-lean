/-
Le Chen. A common shortfall on the line and the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift

/-- L:tt-shortfall on (0,t]. The cost δ B(t) is independent of D.
With distance threshold zero the starting lift witnesses the visit,
and the strict win test excludes exactly the desired weak shortfall. -/
def Box.lineShortfall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ) (B : ℝ → ℝ)
    (δ t₁ : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∀ t : Time, t₁ ≤ (t : ℝ) →
    let b := B (t : ℝ)
    let I : Visit := (exitStarts 0 (D*b^2), 0, 0)
    p D ≤ P.real {ω | ¬ onLine t I (v * (t : ℝ) - δ*b) (N ω) (M ω)}

/-- L:rc-low conditional on the two line inputs of L:rc-box and
L:tt-shortfall. Every path from the indicated interval, with free
terminal site, must obey the same inclusive reward bound. -/
def ConditionalLow.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ D K : ℝ, 1 ≤ D → 1 ≤ K →
    ∃ S η : ℝ, t₀ ≤ S ∧ 0 < η ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let v := Cell.velocity P N (Cell.marks ∘ M) 0
        Box.fullPenalty P N M v B t₀ A c → Box.lineShortfall P N M v B δ t₁ p →
        ∀ s : Time, S ≤ (s : ℝ) →
          let b := B (s : ℝ)
          let I : Visit := (exitStarts 0 (D*b^2), 0, 0)
          let h := v * (s : ℝ) - K*b
          let F := {ω | ¬ onLine s I h (N ω) (M ω)}
          NullMeasurableSet F P ∧ η ≤ P.real F ∧
            ∀ (L : ℕ) [NeZero L], 6 ≤ L →
              let G := {ω | ¬ onRing L s I h (N ω) (M ω)}
              MeasurableSet G ∧ P.real F ≤ P.real G

end TetrominoDeposition.Ring
