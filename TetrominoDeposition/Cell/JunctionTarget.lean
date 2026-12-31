/-
Le Chen. The junction on a maximizing path. Book, Chapter 14 (E:power-junction).
-/
module

public import TetrominoDeposition.Cell.ScaleTrackingTarget
public import TetrominoDeposition.Cell.ScoreLeg
public import TetrominoDeposition.Cell.RestartTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

namespace TetrominoDeposition.Cell

open Chord Graphical

/-- An earlier piece of duration d and a last piece of duration T.
The tilted reward p belongs to the last piece. -/
def optimalSplit (n : Counts) (b : Marks) (u : ℝ) (d T : Time) (x : ℤ) (p : ℝ) :=
  leg n b d (d+T) x 0 u p ∧
    lineScore n b 0 (initialWindow (d+T)) .output u =
      lineScore n b x (initialWindow d) .output u + p

/-- The same integrable error works simultaneously for all maximizing
splits. For the book take d = T - η T. -/
def Junction.{v} : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℕ in atTop,
    ∀ α : unitInterval, 0 < (α:ℝ) →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        let g := velocity P N (marks ∘ M)
        ∀ a K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ usable P N M h a (momentOrder H) →
          ∀ u ν : ℝ, |u| < a → (∀ w, g u + ν*(w-u) ≤ g w) →
            ∀ T d : Time, 1 ≤ (T:ℝ) → d ≤ T →
              let S := heightScale h g a u T 1
              let W := widthScale h g a u T 1
              let F := scoreFromZero N (marks ∘ M) .output u
              let G := fun ω => lineScore (N ω) (marks (M ω)) 0
                (moveWindow d (initialWindow T)) .output u
              IdentDistrib G (F 0 T) P P ∧ Integrable G P ∧
              ∃ U : Ω → ℝ, Integrable U P ∧ (∫ ω, U ω ∂P) ≤ C*S ∧
                ∀ᵐ ω ∂P, 0 ≤ U ω ∧
                  (∃ x p, optimalSplit (N ω) (marks (M ω)) u d T x p) ∧
                  ∀ x p, optimalSplit (N ω) (marks (M ω)) u d T x p →
                    p ≤ G ω ∧
                    S/2 * (|(x:ℝ)-ν*T|/W) ≤ U ω + F x d ω - (d:ℝ)*g u

end TetrominoDeposition.Cell
