/-
Le Chen. G0 for T:line-variance, the common model. The physical height from a flat start on
the line, its description as a path maximum and as the top of the columns, its moments and its
law, and the two parameters of the jar in the statement. Statement only. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Graphical.Reader
public import TetrominoDeposition.Cell.ScoreTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical

/-- The height at site x and physical time t, from height zero at every site at time zero. -/
def lineHeight (n : Counts) (b : Marks) (t : Time) (x : ℤ) : ℕ :=
  flow raise n b 0 0 t x

/-- The variance in the theorem, at the origin. -/
def lineVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Marks) (t : Time) : ℝ :=
  variance (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ)) P

/-- The least positive mass of a mark. Marks of mass zero do not count. -/
def leastMass (μ : Measure Mark) : ℝ :=
  sInf {p | 0 < p ∧ ∃ g : Mark, μ.real {g} = p}

open scoped Classical in
/-- The power of the logarithm: two when rule E has positive mass, otherwise one. -/
def logPower (μ : Measure Mark) : ℕ :=
  if 0 < μ {g | g.2 = true} then 2 else 1

/-- One realization of good clocks, with any marks. -/
structure HeightPaths (n : Counts) (b : Marks) : Prop where
  /-- The flat start. -/
  start : ∀ x, lineHeight n b 0 x = 0
  /-- The height is the largest score of a backward path, over all sites at time zero. -/
  greatest : ∀ t x, IsGreatest {q : ℤ | ∃ y, Cell.passage n b 0 t y x = ↑q} (lineHeight n b t x)
  /-- It is the real score of slope zero with the output fixed. -/
  score : ∀ (t : Time) x,
    (lineHeight n b t x : ℝ) = Cell.lineScore n b x ⟨(0, t), zero_le⟩ .output 0
  /-- It is one plus the highest occupied row of the column, from empty columns. -/
  columns : ∀ t x, lineHeight n b t x = top (flow deposit n b 0 (fun _ => ∅) t x)

/-- Moments of the height at one site and time. The bounds do not depend on the jar. -/
structure HeightMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Marks) (t : Time) (x : ℤ) : Prop where
  measurable : Measurable fun ω => lineHeight (N ω) (B ω) t x
  tail : ∀ k : ℕ, P.real {ω | 4 * k ≤ lineHeight (N ω) (B ω) t x} ≤
    (24 * (t : ℝ)) ^ k / k.factorial
  exponential : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ * lineHeight (N ω) (B ω) t x)) P
  exponential_le : ∀ θ : ℝ, 0 ≤ θ → (∫ ω, Real.exp (θ * lineHeight (N ω) (B ω) t x) ∂P) ≤
    Real.exp (Real.exp (4 * θ) * (24 * t))
  power : ∀ p : ENNReal, p ≠ ⊤ → MemLp (fun ω => (lineHeight (N ω) (B ω) t x : ℝ)) p P

/-- Two sites at one time have one mean and one variance. The mean square of the difference of
their heights is at most four times the variance. -/
structure HeightPairs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Marks) (t : Time) (x y : ℤ) : Prop where
  mean : (∫ ω, (lineHeight (N ω) (B ω) t x : ℝ) ∂P) = ∫ ω, (lineHeight (N ω) (B ω) t y : ℝ) ∂P
  variance_eq : variance (fun ω => (lineHeight (N ω) (B ω) t x : ℝ)) P = lineVariance P N B t
  square : (∫ ω, ((lineHeight (N ω) (B ω) t x : ℝ) - lineHeight (N ω) (B ω) t y) ^ 2 ∂P) ≤
    4 * lineVariance P N B t

/-- The law of the heights at all times and sites depends on the law of a mark alone: not on the
probability space, and not on a translation of the sites. -/
def HeightLaw.{u} (μ : Measure Mark) : Prop :=
  ∀ (Ω Ω' : Type u) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (N : Ω → Counts) (B : Ω → Marks)
    (N' : Ω' → Counts) (B' : Ω' → Marks), Inputs μ P N B → Inputs μ P' N' B' → ∀ d : ℤ,
      IdentDistrib (fun ω (t : Time) (x : ℤ) => lineHeight (N ω) (B ω) t (x + d))
        (fun ω (t : Time) (x : ℤ) => lineHeight (N' ω) (B' ω) t x) P P'

/-- The two parameters of a jar. The least positive mass is attained, and 0 < p_* ≤ 1. -/
structure JarParameters (μ : Measure Mark) : Prop where
  least : IsLeast {p | 0 < p ∧ ∃ g : Mark, μ.real {g} = p} (leastMass μ)
  le_one : leastMass μ ≤ 1
  power_two : logPower μ = 2 ↔ ∃ g : Mark, g.2 = true ∧ 0 < μ.real {g}
  power_one : logPower μ = 1 ↔ ∀ g : Mark, 0 < μ.real {g} → g.2 = false

/-- G0. The model of the theorem for every joint mark law, input space, site and time. -/
def LineModel.{u} : Prop :=
  (∀ n, good n → ∀ b, HeightPaths n b) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], JarParameters μ ∧ HeightLaw.{u} μ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      (∀ᵐ ω ∂P, good (N ω)) ∧ (∀ t x, HeightMoments P N B t x) ∧
        ∀ t x y, HeightPairs P N B t x y

end TetrominoDeposition.LineVariance
