/-
Le Chen. The operations of X06 on the clock space of the statement, with the law μ of
`Reads` itself. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Exchange.OperationsProof
public import TetrominoDeposition.Exchange.Radii.Shell
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ Horizon)
open Graphical (Counts)

/-- A law of the clocks is determined by its image on the axis. -/
lemma law_unique {μ ν : Measure Clock} (h : μ.map Subtype.val = ν.map Subtype.val) : μ = ν := by
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply measurable_subtypeVal ht, h, Measure.map_apply measurable_subtypeVal ht]

/-- One translation, and at every horizon one family of operations, for the law μ of the
statement and all laws of the cuts. -/
theorem operations_at {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads α μ N B) :
    ∃ C : ℝ → ℤ → AxisZ → AxisZ, Translates C ∧
      Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) ∧
      ∀ A : ℝ, ∃ (G : Set Pairs) (swap : Horizon → Pairs → Pairs)
        (fill : Horizon → Pairs → Clock × Clock → Pairs), Operations C A G swap fill ∧
        ∀ (τ : Measure Cut) [IsProbabilityMeasure τ], OperationLaws C A G swap fill μ τ := by
  obtain ⟨C, hm, hC, H⟩ := operationsSupply.{0}
  refine ⟨C, hC, hm, fun A => ?_⟩
  obtain ⟨G, swap, fill, op, h⟩ := H A
  obtain ⟨ν, -, hν, laws⟩ := h α Clock μ N B R.clocks
  obtain rfl : ν = μ := law_unique (hν.trans R.law.symm)
  exact ⟨G, swap, fill, op, laws⟩

/-- The law of the shell estimates, for the clocks of the statement. -/
abbrev shellLaw (μ : Measure Clock) (h : Clock → Cell.RecordZ) : Measure Cell.Copies :=
  ((μ.map h).prod (μ.map h)).prod ((μ.map h).prod (μ.map h))

/-- `view_law` for the clocks of the statement. -/
theorem view_reads {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads α μ N B)
    {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) (A : ℝ)
    (τ : Measure Cut) [IsProbabilityMeasure τ] :
    MeasurePreserving (view C A) (Ordered.jointLaw τ μ) (shellLaw μ (Cell.stored N B)) := by
  obtain ⟨C', -, hC', hl⟩ := axisShift.{0}
  have h := view_law (A := A) (τ := τ) (μ := μ) hC hC' hm fun a d => by
    rw [R.law]; exact (hl α Clock μ N B R.clocks a d).1
  rwa [R.law] at h

/-- The clause `frequency` at every large size, with the power 20 of `Family.Radii`. The
constants and the size come before D, the horizon and the law of the cuts. -/
theorem frequency_reads {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Counts} {B : Clock → Cell.Bits} (R : Reads α μ N B)
    {C : ℝ → ℤ → AxisZ → AxisZ} (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    {U : Shells.Variables.Readers} {σ ρ : ℝ}
    (hF : Shells.Variables.Frequency (shellLaw μ (Cell.stored N B)) U σ (1-ρ/2) (1-ρ/4)) :
    ∃ Z₀ K : ℝ, 1 ≤ Z₀ ∧ 0 < K ∧ ∀ᶠ n : ℝ in atTop, ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
      ∀ (A : ℝ) (τ : Measure Cut) [IsProbabilityMeasure τ],
        (Ordered.jointLaw τ μ).real (Ordered.excess (shellAt C A U σ Z D ρ n)) ≤
          K * n ^ (-20 : ℝ) := by
  obtain ⟨Z₀, K, h1, h2, h3⟩ := hF (1/100) 20 (by norm_num) (by norm_num)
  refine ⟨Z₀, K, h1, h2, h3.mono fun n h Z hZ D hD A τ _ => ?_⟩
  exact shell_frequency (view_reads R hC hm A τ) (h Z hZ D hD).1 (h Z hZ D hD).2

end TetrominoDeposition.Exchange.Radii
