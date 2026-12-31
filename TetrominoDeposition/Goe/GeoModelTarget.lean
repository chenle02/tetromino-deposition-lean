/-
Le Chen. T:goe-flat by the short route, statements only: geometric last passage with fair
coins in direction 1/3, its flat passage time, and the two facts about it that together give
`ShortReference`.
-/
module

public import TetrominoDeposition.Goe.StepComparisonTarget
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Geometric

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### The weights and the passage

A vertex is a pair (i, l), the label i and the level l. A step raises the level by one and the
label by zero or one. -/

/-- One weight at each vertex (label, level). -/
abbrev Weights := ℤ × ℤ → ℕ

/-- The probability 1/2. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Independent weights, equal to j with probability 2^(-j-1) for every j ≥ 0. -/
structure FairWeights {T : Type} [MeasurableSpace T] (μ : Measure T) (w : T → Weights) :
    Prop where
  measurable : Measurable w
  law : ∀ u, HasLaw (fun τ => w τ u) (geometricMeasure half) μ
  independent : iIndepFun (fun u τ => w τ u) μ

/-- Last passage in exactly L steps from (i, l) to (j, l + L), counting the weights at the
arrivals and not the weight at the start. Read only for i ≤ j ≤ i + L. On the two sides of this
triangle one predecessor only is allowed. -/
def passage (w : Weights) (i l : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | L + 1, j =>
    (if j = i then passage w i l L j
      else if j = i + L + 1 then passage w i l L (j - 1)
      else max (passage w i l L j) (passage w i l L (j - 1))) + w (j, l + L + 1)

/-- The passage minus its centring in direction 1/3. The shape is φ(t) = 1 + 2 √(2t(1-t)), with
φ(1/3) = 7/3 and φ'(1/3) = 1, so the centring 7L/3 + (d - L/3) at the displacement d = j - i is
2L + d. -/
def centred (w : Weights) (i l : ℤ) (L : ℕ) (j : ℤ) : ℝ :=
  passage w i l L j - (2 * L + (j - i))

/-- The time of jump k of particle i in the flat exclusion process, by its recurrence
T(i, k) = max (T(i, k-1) + 1) (T(i-1, k-1)) + ξ(i, k), T(i, 0) = 0. The step that keeps the
label costs one more. -/
def flatTime (w : Weights) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, i => max (flatTime w k i + 1) (flatTime w k (i - 1)) + w (i, k + 1)

/-! ### Two identities without probability -/

/-- **The flat start is a maximum of centred passages.** The extra steps change the centring from
2k + d to 3k. -/
def FlatMaximum : Prop :=
  ∀ (w : Weights) (k : ℕ) (j : ℤ),
    IsGreatest ((fun i => centred w i 0 k j) '' Icc (j - k) j) (flatTime w k j - 3 * k)

/-- **The passage composes** at a middle level, over the middle labels that both parts reach. -/
def PassageComposition : Prop :=
  ∀ (w : Weights) (i l j : ℤ) (L M : ℕ), i ≤ j → j ≤ i + (L + M) →
    IsGreatest ((fun r => centred w i l L r + centred w r (l + L) M j) ''
      {r | i ≤ r ∧ r ≤ i + L ∧ r ≤ j ∧ j ≤ r + M}) (centred w i l (L + M) j)

/-! ### The scaling -/

/-- The unit of height: σ³ = v² / (4A) = 24, for v = 18 and A = 27/8. -/
def sigma : ℝ := (24 : ℝ) ^ (1 / 3 : ℝ)

/-- The unit of length: ℓ = 2σ² / v = σ² / 9. -/
def ell : ℝ := sigma ^ 2 / 9

/-- The scales. At a dyadic duration h, the level h n and the label h n / 3 are integers for
large m. -/
def scale (m : ℕ) : ℕ := 3 * 2 ^ m

/-- The label i at the level l, seen from the ray of slope 1/3, in units of ℓ n^(2/3). -/
def site (n : ℕ) (l : ℤ) (i : ℤ) : ℝ := (i - l / 3) / (ell * (n : ℝ) ^ (2 / 3 : ℝ))

/-- The centred passage of duration L from level zero, in units of σ n^(1/3). -/
def scaled (n : ℕ) (w : Weights) (L : ℕ) (i j : ℤ) : ℝ :=
  centred w i 0 L j / (sigma * (n : ℝ) ^ (1 / 3 : ℝ))

/-- The flat passage time at label zero, centred by 3n, in units of σ n^(1/3). -/
def flatScaled (n : ℕ) (w : Weights) : ℝ :=
  (flatTime w n 0 - 3 * n) / (sigma * (n : ℝ) ^ (1 / 3 : ℝ))

/-! ### The two facts -/

/-- **The limit of the geometric model.** Along some subsequence of the scales the flat passage
time converges in law to the flat value of a step evolution of rate two. -/
def GeoEvolution : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
    FairWeights μ w →
    ∃ (φ : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (k : ℝ → Ω → ℝ → ℝ → ℝ), StrictMono φ ∧ StepEvolution P k 2 ∧
      TendstoInDistribution (fun m τ => flatScaled (scale (φ m)) (w τ)) atTop
        (fun ω => forward (k 1 ω) (fun _ => 0) 0) (fun _ => μ) P

/-- **The one-point law of the flat passage time**, from the one-point limit of the flat
exclusion process: the distribution functions converge to F₁(4^(1/3) z) at every real z. -/
def GeoOnePoint : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ] (w : T → Weights),
    FairWeights μ w → ∀ z : ℝ,
    Tendsto (fun n => μ.real {τ | flatScaled n (w τ) ≤ z}) atTop
      (𝓝 (goeCdf ((4 : ℝ) ^ (1 / 3 : ℝ) * z)))

end Geo

/-- **The short reference from the geometric model.** Continuity of F₁ is a separate premise. -/
def ShortFromGeo : Prop :=
  Geo.GeoEvolution → Geo.GeoOnePoint → Continuous goeCdf → ShortReference

end TetrominoDeposition.Goe
