/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

def leftRate (v : ℝ → ℝ) (x : ℝ) := derivWithin v (Iio x) x

def edgeDist (a w : ℝ) := min 1 (a-|w|)

/-- All displacements X with I_{s,w}(X) ≤ e, using both endpoints. -/
def allowed (v : ℝ → ℝ) (a s w e : ℝ) :=
  {X : ℝ | ∀ x ∈ Icc (-a) a, (x-w)*X ≤ s*(v x-v w)+e}

def width (v : ℝ → ℝ) (a s w e : ℝ) :=
  sSup (allowed v a s w e) - sInf (allowed v a s w e)

end Chord

open Chord

/-- E:power-margin in physical units, conditional on the strict chord
at z. The coefficient for h² is explicit. -/
def ChordMargin.{v} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ z ω B : ℝ, 0 < z → 0 < ω → ω < 1 →
        v z - v 0 ≤ (α:ℝ)*(1-ω)*z → z < B → 2*v 0 < (α:ℝ)*ω*B →
        ∃ a ∈ Ioo (ω*z/4) B, leftRate v a ≤ (α:ℝ)*(1-ω/2) ∧
          ∀ h ∈ Ioc (0:ℝ) 1,
            leftRate v a + (α:ℝ)*ω/(6*(B+1))*h^2 ≤ leftRate v (a+h)

/-- E:power-width and E:power-width-size. Joint scaling and
monotonicity imply the two-sided ratio comparison. -/
def ChordWidth : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → (∀ x, v (-x) = v x) →
    ∀ a w : ℝ, 0 < a → |w| < a →
      let D := fun s e => width v a s w e
      ∀ s e : ℝ, 0 < s → 0 < e →
        let S := allowed v a s w e
        S = Icc (sInf S) (sSup S) ∧
        (∀ X ∈ S, |X| ≤ leftRate v a*s + e/edgeDist a w) ∧
        e/a ≤ D s e ∧ D s e ≤ 2*leftRate v a*s + 2*e/edgeDist a w ∧
        (∀ k : ℝ, 0 < k → D (k*s) (k*e) = k*D s e) ∧
        (∀ t d : ℝ, s ≤ t → e ≤ d → D s e ≤ D t d) ∧
        ConcaveOn ℝ (Ioi 0) (D s)

namespace Chord

def objective (v : ℝ → ℝ) (s X x : ℝ) := s*v x - x*X

def bestValue (v : ℝ → ℝ) (a s X : ℝ) :=
  sInf (objective v s X '' Icc (-a) a)

def tiltLoss (v : ℝ → ℝ) (a s X x : ℝ) :=
  objective v s X x - bestValue v a s X

def nearSlopes (v : ℝ → ℝ) (a s X h : ℝ) :=
  {x ∈ Icc (-a) a | objective v s X x ≤ bestValue v a s X + h}

end Chord

/-- The near-minimizing interval, including cases where a minimizer
is an endpoint. The middle half retains the endpoints of that half. -/
def InnerSlopes : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → ∀ a s X h : ℝ, 0 < a → 0 < s → 0 < h →
    let J := nearSlopes v a s X h
    let L := sInf J
    let R := sSup J
    let d := R-L
    (∃ x ∈ Icc (-a) a, bestValue v a s X = objective v s X x) ∧
    J = Icc L R ∧ 0 < d ∧
    (∀ x ∈ Icc (-a) a, ∀ y ∈ J, |x-y| * h ≤ d*(h+tiltLoss v a s X x)) ∧
    ∀ w E : ℝ, |w| < a → 0 ≤ E → X ∈ allowed v a s w E →
      ∀ y ∈ Icc (L+d/4) (R-d/4),
        edgeDist a w*h ≤ 5*edgeDist a y*(E+h) ∧
        allowed v a s y h ⊆ allowed v a s w (9*(E+h))

/-- Conditional deterministic step. p and Z are the reward and
displacement of the chosen piece. Require a lower score test at the
midpoint and upper tests at the quartiles and the reference slope. -/
def TrackingStep : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → ∀ a s X h θ : ℝ,
    0 < a → 0 < s → 0 < h → 0 < θ → θ ≤ 1/13 →
    let J := nearSlopes v a s X h
    let L := sInf J
    let R := sSup J
    let d := R-L
    let y := (L+R)/2
    ∀ w p Z : ℝ, w ∈ Icc (-a) a →
      θ*s*v y-θ*h ≤ p+y*Z →
      p+(y-d/4)*Z ≤ θ*s*v (y-d/4)+θ*h →
      p+(y+d/4)*Z ≤ θ*s*v (y+d/4)+θ*h →
      p+w*Z ≤ θ*s*v w+θ*h →
      let t := (1-θ)*s
      d*|Z-θ*X| ≤ 12*θ*h ∧
      bestValue v a s X - 13*θ*h ≤ bestValue v a t (X-Z) + p ∧
      tiltLoss v a t (X-Z) w ≤ tiltLoss v a s X w + 14*θ*h

def InnerComparison : Prop := InnerSlopes ∧ TrackingStep

/-- The margin is conditional on the strict chord. Tracking requires
four score tests. The two interval statements are deterministic. -/
def ChordGeometry.{v} : Prop := ChordMargin.{v} ∧ ChordWidth ∧ InnerComparison

end TetrominoDeposition.Cell
