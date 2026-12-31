/- Le Chen. X1b. Three assembly implications. -/
module

public import TetrominoDeposition.Sh.VacancyLawsTarget
public import TetrominoDeposition.Sh.AnchorTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory Exchange
universe u

/-- Integrate the change in expected score over price. Square. -/
def PriceFromAge : Prop :=
  AnchorVacancy → AnchorLayer.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B → Joint T A B → AgeLaw P N T A B →
      PriceLaw P N T A B

/-- Evaluate the price identity on two adjacent pairs. Square. -/
def PhysicalFromPrice : Prop :=
  AnchorLayer.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    (∀ A B : Sources, Separated A B → PriceLaw P N T A B) →
      PhysicalLaw P N T

/-- Assemble all the clauses of X1b at one universe. -/
def FromParts : Prop :=
  AnchorVacancy → AnchorLayer.{u} → FirstMerger →
  (∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B →
    Joint T A B ∧ ∀ n, good n → ∀ o : Cut, o.1 ∈ Ioo 0 (T : ℝ) →
      0 ≤ X n T A B o ∧ 0 ≤ Y n T A B o ∧ Y n T A B o ≤ 2) →
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B → AgeLaw P N T A B) →
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B → MeetingLaw P N T A B) →
  PriceFromAge.{u} → PhysicalFromPrice.{u} → AnchorVacancyLaws.{u}

end TetrominoDeposition.Sh.Vacancy
