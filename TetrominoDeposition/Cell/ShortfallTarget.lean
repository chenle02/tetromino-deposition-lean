/-
Le Chen. A common shortfall over an interval on the line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Cell.DeficitTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Cell

open Graphical

def shortOsc (n : ℕ) (y : ℤ) (X : Profile ℝ) : ℝ :=
  (Finset.Icc (-(n:ℤ)) n).sup'
    (show (Finset.Icc (-(n:ℤ)) n).Nonempty from
      ⟨0,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩) fun i => |X (y+i) - X y|

/-- All three moment estimates are in physical units. The center y,
the age and the choice of marked clock realization can vary after
the constants have been chosen. -/
def ShortfallInputs.{u} (α : unitInterval) (B : ℝ → ℝ) : Prop :=
  Tendsto B atTop atTop ∧
  ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M) 0
      ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ y : ℤ,
        let S := fun (i : ℤ) => scoreFromZero N (marks ∘ M) .output 0 i t
        let X := fun ω => S y ω - (t:ℝ)*v
        Integrable (S y) P ∧
        c * B t ≤ (∫ ω, |S y ω - ∫ w, S y w ∂P| ∂P) ∧
        Integrable (fun ω => X ω ^ 2) P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C * B t ^ 2 ∧
        ∀ n : ℕ, 1 ≤ n →
          let U := fun ω => shortOsc n y (fun i => S i ω)
          Integrable (fun ω => U ω ^ 4) P ∧ (∫ ω, U ω ^ 4 ∂P) ≤ C * (n:ℝ)^2

/-- L:tt-shortfall. The weak shortfall and time threshold are uniform
in D. The lower probability may depend on D but is uniform over clocks. -/
def ConditionalShortfall.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ B : ℝ → ℝ, ShortfallInputs.{u} α B →
    ∃ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ ∧ 0 < t₁ ∧ (∀ D, 1 ≤ D → 0 < p D) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          Ring.Box.lineShortfall P N M (velocity P N (marks ∘ M) 0) B δ t₁ p

end TetrominoDeposition.Cell
