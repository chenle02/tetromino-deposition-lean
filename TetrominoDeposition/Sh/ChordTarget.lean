/-
Le Chen. T:sh-order, the common physical chord: P:sh-chord, parts U1, U2 and U3. Statement
only. Book, Chapter 20 (statement, proof). It is stated for every jar with positive
interacting mass, as the proof of the book is written. The square and the bar of the book's
statement are the two Dirac jars. Scores and speed are `Cell.scoreFromZero` and
`Cell.velocity`, the height is that of G0.
-/
module

public import TetrominoDeposition.LineVariance.LineModelTarget
public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Landing.Target
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Landing

/-! ### The clock of the jar -/

/-- e_m: one for rule E and zero for rule S. -/
def chordEdge (g : Mark) : ℕ := if g.2 then 1 else 0

/-- λ = ∑ μ(m) w_m ((w_m - 1)/2 + e_m), the mean speed of either end of the reach. -/
def chordClock (μ : Measure Mark) : ℝ :=
  ∑ g : Mark, μ.real {g} * (width g * (((width g : ℝ) - 1) / 2 + chordEdge g))

/-- The rate, in normalized time, of an outward jump of length d of one end of the reach. -/
def chordJump (μ : Measure Mark) (d : ℕ) : ℝ :=
  (chordClock μ)⁻¹ * ∑ g : Mark, μ.real {g} *
    ((Finset.range (width g)).filter fun j => width g - 1 - j + chordEdge g = d).card

/-- The physical time of the normalized time s. -/
def chordTime (μ : Measure Mark) (s : ℝ) : Time := (s / chordClock μ).toNNReal

/-! ### The reach -/

/-- The sites at time zero reached from the output y at time t. -/
def chordReach (n : Counts) (b : Marks) (t : Time) (y : ℤ) : Set ℤ :=
  {x | Cell.passage n b 0 t x y ≠ ⊥}

/-- The outward reach to the right. -/
def chordRight (n : Counts) (b : Marks) (t : Time) (y : ℤ) : ℕ :=
  (sSup (chordReach n b t y) - y).toNat

/-- The outward reach to the left. -/
def chordLeft (n : Counts) (b : Marks) (t : Time) (y : ℤ) : ℕ :=
  (y - sInf (chordReach n b t y)).toNat

/-- The compound Poisson law at age s with the jump rates above. The jumps are 1, 2, 3, 4. -/
def chordJumpLaw (μ : Measure Mark) (s : ℝ) : Measure ℕ :=
  (Measure.pi fun d : Fin 4 => poissonMeasure (s * chordJump μ (d + 1)).toNNReal).map
    fun k => ∑ d : Fin 4, (d.val + 1) * k d

/-! ### Scores and speed in normalized time -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- F_s(u,y) = H^u_{s/λ}(y) - u y: the largest tilted score with the output y. -/
def chordScore (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks) (s u : ℝ) (y : ℤ)
    (ω : Ω) : ℝ :=
  Cell.scoreFromZero N B .output u y (chordTime μ s) ω

/-- g(u) = v_μ(u) / λ. -/
def chordSpeed (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (u : ℝ) : ℝ :=
  Cell.velocity P N B u / chordClock μ

/-- p is a supporting slope of g at zero. -/
def IsChordSlope (g : ℝ → ℝ) (p : ℝ) : Prop := ∀ u : ℝ, g 0 + p * u ≤ g u

/-- The centred score F_s(u,y) - s g(u) has L^p norm at most b. -/
def ChordNorm (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (p : ℕ) (s u : ℝ) (y : ℤ) (b : ℝ) : Prop :=
  let X := fun ω => chordScore μ N B s u y ω - s * chordSpeed μ P N B u
  MemLp X p P ∧ eLpNorm X p P ≤ ENNReal.ofReal b

/-- E:sh-chord-U: both secants of g from zero to ±z have slope at most 1 - ω outwards. -/
def ChordSecants (g : ℝ → ℝ) (z ω : ℝ) : Prop :=
  0 < z ∧ 0 < ω ∧ ω < 1 ∧ max (g z) (g (-z)) ≤ g 0 + (1 - ω) * z

/-! ### The statement -/

/-- **U1, the reach.** On good clocks the reached sites form an interval around the output,
which grows as the search goes back in time. Each outward reach at age s has the compound
Poisson law, with mean s and jumps at most four. The two reaches need not be independent. -/
def ChordReachLaw.{w} : Prop :=
  (∀ n : Counts, good n → ∀ (b : Marks) (y : ℤ),
    (∀ t : Time, chordReach n b t y = Icc (y - chordLeft n b t y) (y + chordRight n b t y)) ∧
    ∀ r t : Time, r ≤ t → {x | Cell.passage n b r t x y ≠ ⊥} ⊆ chordReach n b t y) ∧
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B → ∀ s : ℝ, 0 ≤ s → ∀ y : ℤ,
      ∀ R ∈ ({chordRight, chordLeft} : Set (Counts → Marks → Time → ℤ → ℕ)),
        let X := fun ω => R (N ω) (B ω) (chordTime μ s) y
        HasLaw X (chordJumpLaw μ s) P ∧ Integrable (fun ω => (X ω : ℝ)) P ∧
          ∫ ω, (X ω : ℝ) ∂P = s

/-- **U1, the speed.** g is convex and 1-Lipschitz. -/
def ChordSpeedShape.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      ConvexOn ℝ univ g ∧ ∀ u u' : ℝ, |g u - g u'| ≤ |u - u'|

/-- **U1, a strict chord.** Two strict secants give a power saving in L⁴ near zero tilt. No
symmetry and no derivative of g is assumed. The constants come before the clocks. -/
def ChordStrict.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ → ∀ z ω : ℝ,
    ∃ γ U C : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < U ∧ 0 < C ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        ChordSecants (chordSpeed μ P N B) z ω →
        ∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
          ChordNorm μ P N B 4 s u y (C * s ^ (1 / 2 - γ))

/-- **U2, an extreme slope.** If 1 and a smaller number are supporting slopes at zero, or -1 and
a larger number, then the flat score has error s^(1/16) in L^80. -/
def ChordExtreme.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ → ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      let g := chordSpeed μ P N B
      (IsChordSlope g 1 ∧ ∃ p < 1, IsChordSlope g p) ∨
          (IsChordSlope g (-1) ∧ ∃ p > -1, IsChordSlope g p) →
        ∀ s : ℝ, 1 ≤ s → ∀ y : ℤ, ChordNorm μ P N B 80 s 0 y (C * s ^ (1 / 16 : ℝ))

/-- E:sh-chord-3, the second condition: t^(-1/8) Var H_t(0) has upper limit infinity. -/
def ChordVarianceLarge (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) : Prop :=
  ∀ M : ℝ, ∃ᶠ t : Time in atTop, M < (t : ℝ) ^ (-(1 / 8) : ℝ) * LineVariance.lineVariance P N B t

/-- **U3, a lower variance test.** If some supporting slope is in (-1,1) and the variance of the
flat height is not O(t^(1/8)), then the two secants are strict, U1 applies, and the variance is
at most C t^(1-2γ) in physical time. -/
def ChordVarianceTest.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∃ z ω γ U C : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ 0 < U ∧ 0 < C ∧
      ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
        (∃ p : ℝ, -1 < p ∧ p < 1 ∧ IsChordSlope (chordSpeed μ P N B) p) →
        ChordVarianceLarge P N B →
        ChordSecants (chordSpeed μ P N B) z ω ∧
        (∀ s : ℝ, 1 ≤ s → ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
          ChordNorm μ P N B 4 s u y (C * s ^ (1 / 2 - γ))) ∧
        ∀ t : Time, 1 ≤ t → LineVariance.lineVariance P N B t ≤ C * (t : ℝ) ^ (1 - 2 * γ)

/-- **P:sh-chord.** -/
def CommonChord.{w} : Prop :=
  ChordReachLaw.{w} ∧ ChordSpeedShape.{w} ∧ ChordStrict.{w} ∧ ChordExtreme.{w} ∧
    ChordVarianceTest.{w}

end TetrominoDeposition.Sh
