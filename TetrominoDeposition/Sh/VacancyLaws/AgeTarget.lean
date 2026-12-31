/- Le Chen. X1b. Four steps for the signed age identity. -/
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

open MeasureTheory
universe u

/-- At an actual ring, the value just before the launch in backward
age minus the value just after. The price is unchanged. -/
def dropAt (n : Counts) (T : Time) (A B : Sources) (b : ℝ) (t : Time) :=
  base (rows n T A B (pre t)) b - base (rows n T A B (post t)) b

/-- Ages in (a,d), written in physical time. -/
def piece (n : Counts) (T : Time) (A B : Sources) (a d b : ℝ) (t : Time) : ℝ :=
  if (t : ℝ) ∈ Ioo ((T : ℝ)-d) ((T : ℝ)-a) then dropAt n T A B b t else 0

/-- Deterministic replacement for differentiating the finite box.
There is no jump at either endpoint under the quietness hypotheses. -/
def Telescope : Prop :=
  AnchorVacancy → ∀ n : Counts, good n → ∀ T : Time, 0 < T →
  ∀ A B : Sources, Separated A B → ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ (T:ℝ) →
    (∀ j, ¬ring n j (T-a.toNNReal)) → (∀ j, ¬ring n j (T-d.toNNReal)) →
    ∀ b : ℝ,
      {p : ℤ × Time | p.2 ≤ T ∧ ring n p.1 p.2 ∧ piece n T A B a d b p.2 ≠ 0}.Finite ∧
      base (atAge n T A B a) b - base (atAge n T A B d) b =
        ∑' j : ℤ, ∑' t : {t : Time // t ≤ T ∧ ring n j t}, piece n T A B a d b t

/-- A bound before cancellation, simultaneous for all cuts and prices. -/
def absoluteCost (D : Rows) (b : ℝ) : ℝ :=
  |base D b| + (∑' i, |last D b i - base D b|) + ∑' j, |first D b j - base D b|

def Domination : Prop :=
  AnchorVacancy → AnchorLayer.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B →
      ∃ M : Ω → ℝ, Integrable M P ∧ ∀ᵐ ω ∂P, 0 ≤ M ω ∧
        ∀ s ∈ Icc 0 (T:ℝ), ∀ b : ℝ,
          absoluteCost (atAge (N ω) T A B s) b ≤ M ω * (1 + |b|)

/-- Negative age derivative in integrated form, with ties still allowed.
Pairing at nonexceptional prices is a later step. -/
def MeanChange : Prop :=
  AnchorVacancy → AnchorLayer.{u} → Telescope → Domination.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B → Joint T A B →
      ∀ a d : ℝ, 0 ≤ a → a ≤ d → d ≤ (T:ℝ) → ∀ b : ℝ,
        meanBase P N T A B a b - meanBase P N T A B d b =
          integralOn P N T A B generator a d b

/-- Local absolute integrability, the common full-measure set of prices,
and all bounded price intervals. -/
def AgeFromChange : Prop :=
  AnchorVacancy → AnchorLayer.{u} → Telescope → Domination.{u} → MeanChange.{u} →
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ T : Time, 0 < T →
    ∀ A B : Sources, Separated A B → Joint T A B → AgeLaw P N T A B

end TetrominoDeposition.Sh.Vacancy
