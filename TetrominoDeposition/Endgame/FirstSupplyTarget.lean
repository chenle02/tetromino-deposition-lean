/-
Le Chen. The first interval for the stationary and the Gaussian start. Book, Chapter 16 (in
the proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.LocalSupplyTarget
public import TetrominoDeposition.Endgame.TripleFirstTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell

universe u

/-- T08. One array of rows on the clocks of the first interval, chosen before the
input profile, serves both starts. For the stationary law σ the pinned output has law
σ at every integer age. For a Gaussian walk the output law is the law of the actual
pinned heights. -/
def FirstSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v B : ℝ → ℝ,
    CommonVelocityOn.{u} α v → PhysicalScaleProps v B → FixedTailBounds.{u} α v B →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let D := lineData v B N M
      ∃ rows : ℕ → Ω → Offers.Rows,
        let ρ := fun n => P.map (rows n)
        (∀ n, AEMeasurable (rows n) P ∧ IsProbabilityMeasure (ρ n) ∧
          ∀ᵐ w ∂P, ∀ j i : ℤ,
            let q := Cell.passage (N w) (Cell.marks (M w)) 0 n i j
            (q = ⊥ → rows n w j i = (false, 0)) ∧
            ∀ k : ℤ, q = ↑k → rows n w j i = (true, (k : ℝ) - n * v 0)) ∧
        (∀ σ : Gaussian.Law, StationaryRoughness.{u} α (v 0) σ →
          Offers.Pinned σ ∧
          (∀ n : ℕ, (P.prod σ).map (Triple.pinnedHeight D n) = σ) ∧
          ∀ d₀ e : ℝ, 0 < d₀ → 0 < e → Offers.First D.B d₀ e ρ σ (fun _ => σ)) ∧
        ∀ (d : ℝ≥0) (ν : Gaussian.Law) [IsProbabilityMeasure ν], Gaussian.Walk ν d →
          let out := fun n : ℕ => (P.prod ν).map (Triple.pinnedHeight D n)
          (∀ n, IsProbabilityMeasure (out n) ∧ Offers.Pinned (out n)) ∧
          ∀ d₀ e : ℝ, 0 < d₀ → 0 < e → Offers.First D.B d₀ e ρ ν out

end TetrominoDeposition.Endgame
