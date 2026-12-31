/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d split into parts a–c. Interfaces for the
proof of the power decay of the admissible slope. Book, Chapter 20, which follows the records
proof of L:power-gap-lower (Chapter 14). The interfaces copy those of the Lean proof of that
lemma: Ages.Diagram.HitList, LongLists and GapRow (Ages/GapList.lean, Ages/GapRow.lean).
Adapted from Sh/Decay/PartsTarget.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PartsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

universe u

/-- The lower bound of I1, extended to ages between one and two. -/
def Lower : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ T : Time, 1 ≤ T →
        c * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + Upright.Growth.mad P N T 0

/-- I1 to I3 together with Q0, and the lower bound used to choose records. -/
def Inputs : Prop := UprightScales.Inputs.{u} ∧ Lower.{u}

/-- A single decay exponent and constant for all envelopes with the given cap. -/
def PowerDecay : Prop :=
  ∀ (g : ℝ → ℝ) (L : Time → ℝ), Upright.Scale.Common.{u} g L →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h₀ ∈ Ioc 0 δ, ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧
      ∀ B h : Time → ℝ, Upright.Scale.Envelope g L B h h₀ →
        ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)

/-- The body of Q4 at one cap and one envelope: the speed g, the deviations L and the
pinned flat past law ν of every clock space, with the scales, ratios, displacement and
past bounds of S1 and S2. -/
def Scaled (g : ℝ → ℝ) (L : Time → ℝ) (ν : Measure (Profile ℝ)) (cap : ℝ)
    (B h : Time → ℝ) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    Upright.Growth.speed P N = g ∧ ∀ t : Time, Upright.Growth.mad P N t 0 = L t) ∧
  Upright.Equilibrium.Attains.{u} 0 ν ∧ Upright.Equilibrium.Gain.{u} (g 0) ν ∧ Upright.Tilts.CommonPast.{u} 0 ν ∧
  cap ∈ Ioc (0 : ℝ) 1 ∧
  ∃ (τ : Time → Time) (C c ζ : ℝ), 0 < C ∧ 0 < c ∧ 0 < ζ ∧ Upright.Scale.Envelope g L B h cap ∧
    Upright.Scale.Ratios B h C c ζ ∧ (∀ T : Time, 1 ≤ T → (τ T : ℝ) ≤ C * T) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      Upright.Scale.Displacement P N (g 0) C c B h τ ∧ Upright.Scale.PastBounds P N ν (g 0) C B h

/-- Record ages: each is a record of the envelope (B = 1 + L there), the envelope at least doubles
from one to the next, and the slopes do not increase. As Ages.Diagram.HitList. -/
structure HitList (L B h : Time → ℝ) (T : ℕ → Time) : Prop where
  one : ∀ i, 1 ≤ T i
  record : ∀ i, B (T i) = 1 + L (T i)
  twice : ∀ i, 2 * B (T i) ≤ B (T (i + 1))
  anti : Antitone fun i => h (T i)

/-- Arbitrarily long runs of consecutive records whose slopes stay within a factor two.
As Ages.Diagram.LongLists. -/
def LongLists (h : Time → ℝ) (T : ℕ → Time) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ i : ℕ, h (T i) / 2 < h (T (i + N))

/-- S = P(m₀)/(m₀ h) at the dyadic m₀ = 2^n, D. As Ages.Diagram.gapSlope. -/
def rowSlope (b : ℝ) (n : ℕ) (P : Profile ℝ) : ℝ :=
  P (2 ^ n) / (b * 2 ^ n)

/-- Records along which the pinned flat past is close to the line of slope S h at every
deterministic site within a bounded multiple of the width, E:sh-scales-15. As
Ages.Diagram.GapRow. -/
structure Row (L B h : Time → ℝ) (ν : Measure (Profile ℝ)) where
  time : ℕ → Time
  level : ℕ → ℕ
  one : ∀ n, 1 ≤ time n
  grow : Tendsto time atTop atTop
  record : ∀ n, B (time n) = 1 + L (time n)
  lower : ∀ n, (2 : ℝ) ^ level n ≤ Upright.Scale.reach B h (time n)
  upper : ∀ n, Upright.Scale.reach B h (time n) < 2 * (2 : ℝ) ^ level n
  point : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let t := time n
    ∀ i : ℤ, |(i : ℝ)| ≤ A * Upright.Scale.reach B h t →
      ν.real {P | ε * B t < |P i - rowSlope (h t) (level n) P * i * h t|} ≤ ε

/-- **Q5d-a.** Records exist with at least logarithmically many hits, D. If no list of records has
arbitrarily long runs within a factor two, the slope decays like a power, D. -/
def Hits : Prop :=
  Inputs.{u} → ∀ g L ν cap B h, Scaled.{u} g L ν cap B h →
    (∀ T : ℕ → Time, HitList L B h T → ¬ LongLists h T) →
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)

/-- **Q5d-b.** Long runs give a row, D: Jensen on √(1+x²) at dyadic sites, the mesh, the linear
fit E:sh-scales-15. -/
def Runs : Prop :=
  Inputs.{u} → ∀ g L ν cap B h, Scaled.{u} g L ν cap B h →
    ∀ T : ℕ → Time, HitList L B h T → LongLists h T → Nonempty (Row L B h ν)

/-- **Q5d-c.** There is no row for a small cap, D: E:sh-scales-16–18, the joint limit and Y = 0,
the case S = 0, and the count of interval maxima. -/
def NoRow : Prop :=
  Inputs.{u} → ∃ δ : ℝ, 0 < δ ∧ ∀ g L ν cap B h, cap ≤ δ → Scaled.{u} g L ν cap B h →
    Row L B h ν → False

/-- Power decay from the records, the row construction and the exclusion of rows. -/
def FromParts : Prop :=
  Hits.{u} → Runs.{u} → NoRow.{u} → Inputs.{u} → UprightEnvelope.{u} → PowerDecay.{u}

end TetrominoDeposition.Sh.UprightSecants.Decay
