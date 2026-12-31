/-
Le Chen. T:power-velocity, statement only: the set of slopes at which the sticky score
fluctuates little at some late age is small in the measure g'', at every fraction in [0,1]
with common constants. Book, Chapter 1, with Chapter 14 for the scores and for the measure.
The last two definitions are for the passage to fraction zero.
-/
module

public import TetrominoDeposition.Mix.OrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

/-! ### The quantities at one fraction -/

/-- D s v is the mean absolute deviation and V s v is the variance of the score at age s from
slope v, for every realization. The scores are square integrable. -/
def ScoreSpread (α : unitInterval) (D V : ℝ≥0 → ℝ → ℝ) : Prop :=
  ∀ (v : ℝ) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (G : S → ℝ≥0 → ℝ), IsScore α v P G → ∀ s : ℝ≥0,
      let X := fun ω => G ω s
      MemLp X 2 P ∧ D s v = ∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P ∧ V s v = variance X P

/-- On [-4R,4R] the speed is differentiable and its derivative is continuous and strictly
increasing. -/
def StrictBand (g : ℝ → ℝ) (R : ℝ) : Prop :=
  (∀ v ∈ Icc (-(4 * R)) (4 * R), DifferentiableAt ℝ g v) ∧
  ContinuousOn (deriv g) (Icc (-(4 * R)) (4 * R)) ∧
  StrictMonoOn (deriv g) (Icc (-(4 * R)) (4 * R))

/-- μ is the measure of the book on [-R,R]: the mass of [a,b] is g'(b) - g'(a). There is no mass
outside. -/
def VelocityMeasure (g : ℝ → ℝ) (R : ℝ) (μ : Measure ℝ) : Prop :=
  μ (Icc (-R) R)ᶜ = 0 ∧
  ∀ a b : ℝ, -R ≤ a → a ≤ b → b ≤ R → μ (Icc a b) = ENNReal.ofReal (deriv g b - deriv g a)

/-! ### The theorem -/

/-- **T:power-velocity, statement only.** The half-width R is chosen first. The speed g, the
moments D and V and the measure μ are those of the fraction. The constants C are chosen after
the exponent and before the fraction, the age A and the threshold M. -/
def PowerVelocityTarget : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ (g : unitInterval → ℝ → ℝ) (D V : unitInterval → ℝ≥0 → ℝ → ℝ)
      (μ : unitInterval → Measure ℝ),
    (∀ α, ScoreSpeed.{u} α (g α) ∧ ScoreSpread.{u} α (D α) (V α) ∧ StrictBand (g α) R ∧
      VelocityMeasure (g α) R (μ α)) ∧
    -- E:power-velocity
    (∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (A M : ℝ), 2 ≤ A → 1 ≤ M →
      μ α {v | v ∈ Icc (-R) R ∧ sInf ((fun s : ℝ≥0 => 1 + D α s v) '' {s | A ≤ s}) ≤ M} ≤
        ENNReal.ofReal (C * A ^ (-1 + ζ) * M ^ 3)) ∧
    -- E:power-velocity-all
    (∀ η : ℝ, 0 < η → η < 2 / 3 → ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (A : ℝ), 2 ≤ A →
      ∃ E ⊆ deriv (g α) '' Icc (-R) R, volume E ≤ ENNReal.ofReal (C * A ^ (-η)) ∧
        ∀ v ∈ Icc (-R) R, deriv (g α) v ∉ E →
          ∀ s : ℝ≥0, A ≤ s → A ^ (2 / 3 - η) < V α s v) ∧
    -- E:power-velocity-liminf
    ∀ α : unitInterval, ∀ᵐ v ∂μ α,
      2 / 3 ≤ liminf (fun s : ℝ≥0 => Real.log (V α s v) / Real.log s) atTop

/-! ### The passage to fraction zero -/

/-- The estimate behind the first display, at one fraction. With b = C A^θ (1 + D_t(v)) and
h = c / (b log(2+A)^8), the gap of the speed at v with step h is at most b / A, for all ages
t ≥ A ≥ 2. For given A, t and v this is one inequality between D_t(v) and three values of g. -/
def AgeGapAt (α : unitInterval) (R θ c C : ℝ) : Prop :=
  ∀ (g : ℝ → ℝ) (D V : ℝ≥0 → ℝ → ℝ), ScoreSpeed.{u} α g → ScoreSpread.{u} α D V →
    ∀ v : ℝ, |v| ≤ R → ∀ (A : ℝ) (t : ℝ≥0), 2 ≤ A → A ≤ t →
      let b := C * A ^ θ * (1 + D t v)
      let h := c / (b * Real.log (2 + A) ^ 8)
      A * ((g (v + h) + g (v - h)) / 2 - g v) ≤ b

/-- **The passage to the limit.** If the estimate holds at every positive fraction with common
constants, it holds at fraction zero with the same constants. -/
def AgeGapPassage : Prop :=
  ∀ R θ c C : ℝ, 0 < c → 0 < C →
    (∀ α : unitInterval, 0 < (α : ℝ) → AgeGapAt.{u} α R θ c C) → AgeGapAt.{u} 0 R θ c C

end TetrominoDeposition.Mix
