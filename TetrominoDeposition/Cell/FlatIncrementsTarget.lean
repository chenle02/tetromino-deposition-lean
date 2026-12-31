/-
Le Chen. Flat spatial moments from the weighted increments of the excess functions. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ShortfallSupplyTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Endgame

universe u

namespace FlatIncrements

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The flat field at age t, the field of `FlatSpatialMoments`: H_t(i). -/
def field (N : Ω → Counts) (M : Ω → Bits) (t : Time) (i : ℤ) (ω : Ω) : ℝ :=
  scoreFromZero N (marks ∘ M) .output 0 i t ω

/-- X_n = H_t(0) − H_t(n). -/
def diff (N : Ω → Counts) (M : Ω → Bits) (t : Time) (n : ℕ) (ω : Ω) : ℝ :=
  field N M t 0 ω - field N M t n ω

/-- U_n(a) = E(X_n − a)₊. -/
def excess (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (n : ℕ)
    (a : ℤ) : ℝ :=
  ∫ ω, max (diff N M t n ω - a) 0 ∂P

/-- T_p = (E(1 + |X_n|)^(p+2))^(p/(p+2)). -/
def scale (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (n p : ℕ) : ℝ :=
  (∫ ω, (1 + |diff N M t n ω|) ^ (p+2) ∂P) ^ ((p:ℝ) / (p+2))

end FlatIncrements

open FlatIncrements

/-- All moments at a fixed age are finite (Chapter 15). -/
def FixedMoments (α : unitInterval) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M → ∀ t : Time, 1 ≤ (t:ℝ) →
      ∀ i : ℤ, AEMeasurable (field N M t i) P ∧
        ∀ q : ℕ, Integrable (fun ω => |field N M t i ω| ^ q) P

/-- E:fixed-weight from age one, with the sign of each increment from
L:fixed-hole. C precedes the space, age, distance and order. -/
def IncrementWeights (α : unitInterval) : Prop :=
  ∃ C : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M → ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ,
      let g := fun a : ℤ => (1 + |(a:ℝ)|) ^ p *
        (excess P N M t (n+1) a - excess P N M t n a)
      (∀ a : ℤ, excess P N M t n a ≤ excess P N M t (n+1) a) ∧
        Summable g ∧ ∑' a, g a ≤ C p * scale P N M t n p

/-- Moments of the first bond from age one (L:power-spatial-tail).
K precedes the space and age. -/
def FirstBond (α : unitInterval) : Prop :=
  ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
    MarkedClocks α P N M → ∀ t : Time, 1 ≤ (t:ℝ) → ∀ p : ℕ,
      Moment P (diff N M t 1) p (K p) 1

/-- The higher-moment step of T:fixed-space (Chapter 15). -/
def FlatSpatialFromWeights : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FixedMoments.{u} α → IncrementWeights.{u} α →
    FirstBond.{u} α → FlatSpatialMoments.{u} α

end TetrominoDeposition.Cell
