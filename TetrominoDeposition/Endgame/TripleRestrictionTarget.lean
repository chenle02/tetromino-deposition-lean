/-
Le Chen. Removing the two restrictions in the covariance comparison. Book, Chapter 16 in
L:tt-double.
-/
module

public import TetrominoDeposition.Endgame.TripleAssemblyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

namespace Triple

/-- In physical units, each fixed moment norm decays faster than every power. -/
def RapidLosses (ω : ℕ → Measure (Middle → ℝ)) (ω' : ℕ → Measure (Fresh → ℝ)) : Prop :=
  ∀ L : ℝ, 0 < L →
    AtScale ω .loss (fun n => (n : ℝ) ^ (-L)) ∧
    AtScale ω' .loss (fun n => (n : ℝ) ^ (-L))

/-- Covariance of the full increment with the squared middle profile difference. -/
def middleCov (r : ℕ) (M : Measure MiddleSample) : ℝ :=
  covariance (fun s : MiddleSample => s.2.2.2 - s.2.2.1 0)
    (fun s => (profile s r - profile s (-(r : ℤ))) ^ 2) M

/-- Covariance of the full fresh gain with the squared fresh walk difference. -/
def freshCov (r : ℕ) (F : Measure FreshSample) : ℝ :=
  covariance (fun s : FreshSample => s.2.2)
    (fun s => (s.2.1 r - s.2.1 (-(r : ℤ))) ^ 2) F

end Triple

/-- The rapid loss bounds give the unit scale used by TripleAssembly and
both negligible errors used by DoubleCurvature, on the same samples. -/
def TripleRestriction : Prop :=
  ∀ (b : ℕ → ℝ) (ε : ℝ), 0 < ε → Doubling.Scale b →
    (∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ)) →
    ∀ (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
      (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)],
    let r := Doubling.radius b ε
    let ω := fun n => (M n).map (Triple.readMiddle (r n))
    let ω' := fun n => (F n).map (Triple.readFresh (r n))
    let P := fun n => Triple.middleLaw (b n) (r n) (M n)
    let Q := fun n => Triple.freshLaw (b n) (r n) (F n)
    let U := fun n => Triple.middleCov (r n) (M n)
    let V := fun n => Triple.freshCov (r n) (F n)
    Triple.Gains ω ω' b → Triple.Endpoints ω ω' r → Triple.RapidLosses ω ω' →
    Triple.Losses ω ω' ∧ Doubling.Restriction b P U ∧ Doubling.Restriction b Q V

end TetrominoDeposition.Endgame
