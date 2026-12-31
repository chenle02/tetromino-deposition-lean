/-
Le Chen. Single-site recovery before the observation. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountTarget
public import TetrominoDeposition.Cell.FreshTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

/-- A common polynomial budget for the number of choices, the recovery
radius and the additive error in the recovered count. -/
def budget (A x : ℝ) : ℕ := ⌈A * (1+x)^A⌉₊

variable {Ω : Type u} [MeasurableSpace Ω]

def charge (μ : Measure Ω) (S : Set Ω) (Z : Ω → ℕ) (d j : ℕ) : ℝ≥0∞ :=
  ∫⁻ w, S.indicator (fun w => ((Z w : ℝ≥0∞) + d)^j) w ∂μ

/-- One winner W for every site and every successful choice. The gate
reads only the unchanged prefix preceding the earliest possible slab. -/
def SiteRecovery (μ : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (t s : Time) (y : ℤ) (j : ℕ) (h P lam₀ ω A B D c : ℝ) : Prop :=
  let X := fun w => restart (fun _ => s + (2*h^P).toNNReal) (fieldOf (N w) (M w))
  let U := fun x w => sites (N w) (marks (M w)) t s y x
  let Z := fun x w => count (N w) (marks (M w)) t s y x
  let d := budget A h
  let u := fun l : ℕ => (2:ℝ)^l
  let m := fun l => budget A (u l)
  ∃ W : Ω → ℤ, AEMeasurable W μ ∧ (∀ᵐ w ∂μ, W w ∈ U 0 w) ∧
    ∀ i : ℤ, ∃ (S : Fin d → Set Ω) (F : (l : ℕ) → Fin (m l) → Set Ω),
      (∀ q, NullMeasurableSet (S q) μ) ∧ (∀ l q, NullMeasurableSet (F l q) μ) ∧
      (∀ᵐ w ∂μ, i ∈ U h w ↔ (∃ q, w ∈ S q) ∨
        ∃ l, h ≤ D * u l ∧ ∃ q, w ∈ F l q) ∧
      ∀ G : Set ClockField, MeasurableSet G →
        let E := X ⁻¹' G
        (∀ q, charge μ (E ∩ S q) (Z h) 0 j ≤
          ENNReal.ofReal (A * Real.exp (A * h^(1-lam₀))) *
            charge μ (E ∩ {w | |i - W w| ≤ (d : ℤ)}) (Z (B*h)) d j) ∧
        (∀ l, h ≤ D * u l → ∀ q, charge μ (E ∩ F l q) (Z h) 0 j ≤
          ENNReal.ofReal (A * Real.exp (-c * (u l)^(1-ω))) *
            charge μ (E ∩ {w | ∃ k ∈ U (D * u l) w, |i - k| ≤ (m l : ℤ)})
              (Z (D * u l)) (m l) j)

end FixedCount

/-- Estimates for one site and one choice or recorded failure. The
short search is excluded here and included in FixedCountRecursion. -/
def FixedSiteRecovery (α : unitInterval) : Prop :=
  ∃ lam₀ ω P₀ : ℝ, 0 < lam₀ ∧ lam₀ < 1 ∧ 0 < ω ∧ ω < lam₀ / 2 ∧ 1 ≤ P₀ ∧
    ∀ P : ℝ, P₀ ≤ P → ∀ j : ℕ, ∃ A B D c H : ℝ,
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ (t s : Time), s ≤ t → ∀ (y : ℤ) (h : ℝ), H ≤ h → (s : ℝ) ≤ 3 * h ^ P →
          2 * h ^ P ≤ (t:ℝ) - s → FixedCount.SiteRecovery μ N M t s y j h P lam₀ ω A B D c

/-- Sum the original-law recovery estimates and supply the recursion. -/
def FixedRecoverySupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FixedSiteRecovery.{u} α → FixedCountRecursion.{u} α

end TetrominoDeposition.Cell
