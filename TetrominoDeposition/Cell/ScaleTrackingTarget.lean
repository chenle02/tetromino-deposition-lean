/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

def base (H : ℝ) := (2:ℝ)^H
def momentOrder (H : ℝ) := H^10
def divisions (H : ℝ) := 100*H
def periodRatio (H : ℝ) := (base H)^(2000*(divisions H+2))

def powers (H K ζ : ℝ) : TailParameters :=
  ⟨K, ζ, 1/H^4, 1/H^3, (1/H^4)/8⟩

def Relevant (P : TailParameters) (v : ℝ → ℝ) (a w T r : ℝ) :=
  |w| < a ∧ heightScale P v a w T 1 ≤ T^((1:ℝ)/2+P.δ) ∧
    1 ≤ r ∧ r ≤ T^(4*P.δ)

end Chord

open Chord

/-- Real H includes H a large integer. C is any nonnegative constant
in the test for raising R to a small power. -/
def ParameterBounds : Prop :=
  ∀ H K ζ : ℝ, 204000 ≤ H → 1 ≤ K → 0 < ζ → ζ ≤ 1 →
    let P := powers H K ζ
    let R := periodRatio H
    P.Valid ∧ 2 ≤ R ∧ 8 ≤ momentOrder H ∧ 1 < P.ε*momentOrder H ∧
    (∀ C : ℝ, 0 ≤ C → 204000*C ≤ H → R^(C*P.τ) ≤ 2)

/-- Ratio comparison at all interior slopes, and absolute bounds in
the relevant range. T is large only in terms of H. -/
def NumericalScales : Prop :=
  ∀ H K ζ : ℝ, 204000 ≤ H → 1 ≤ K → 0 < ζ → ζ ≤ 1 →
    let P := powers H K ζ
    let R := periodRatio H
    ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → (∀ x, v (-x) = v x) →
      ∀ a w T : ℝ, |w| < a → 1 ≤ T → R ≤ T^((1:ℝ)/2000) →
        let S := heightScale P v a w
        let W := widthScale P v a w
        ∀ r : ℝ, 1 ≤ r →
          (∀ s ∈ Icc (T/R) (2*T), 1 ≤ s ∧
            (s/T)^((1:ℝ)/2)/2 ≤ S s r/S T r ∧
            S s r/S T r ≤ 2*(s/T)^((1:ℝ)/2)) ∧
          (Relevant P v a w T r →
            T^(-(1:ℝ)/2000) ≤ T^(-2*P.δ/P.τ) ∧ T^(-2*P.δ/P.τ) ≤ edgeDist a w ∧
            S T r ≤ T^((501:ℝ)/1000) ∧
            ∀ s ∈ Icc (T/R) (2*T),
              T^((499:ℝ)/1000) ≤ S s r ∧ S s r ≤ T^((502:ℝ)/1000) ∧
              S s r/a ≤ W s r ∧ W s r ≤ (4*|leftRate v a|+2)*T)

def RelevantScales : Prop := ParameterBounds ∧ NumericalScales

namespace Chord

def share : ℝ := 1/1000

def pieceTolerance (s e l : ℝ) := e*(l/s)^((1:ℝ)/4)

def middleBand (v : ℝ → ℝ) (a l X h : ℝ) :=
  let J := nearSlopes v a l X h
  let d := sSup J-sInf J
  Icc (sInf J+d/4) (sSup J-d/4)

def fourTests (v : ℝ → ℝ) (a l X h w p Z : ℝ) :=
  let J := nearSlopes v a l X h
  let d := sSup J-sInf J
  let y := (sInf J+sSup J)/2
  share*l*v y-share*h ≤ p+y*Z ∧
  p+(y-d/4)*Z ≤ share*l*v (y-d/4)+share*h ∧
  p+(y+d/4)*Z ≤ share*l*v (y+d/4)+share*h ∧
  p+w*Z ≤ share*l*v w+share*h

def pieceBound (P : TailParameters) (v : ℝ → ℝ) (a w s e E : ℝ) :=
  513000 * (envelope P v a w s e / e) * (1+E/e)^(P.τ+P.ε)

def piecePower (P : TailParameters) := 1/4-P.δ-P.τ/4

end Chord

/-- Deterministic step conditional on the four score tests. At l = s
the loss hypothesis is precisely the original loss bound E. -/
def TrackingBudget : Prop :=
  ∀ v : ℝ → ℝ, ConvexOn ℝ univ v →
    ∀ a w s e E l X : ℝ, |w| < a → 0 < e → 0 ≤ E → 0 < l → l ≤ s →
      let h := pieceTolerance s e l
      tiltLoss v a l X w + 56*h ≤ E+56*e →
      ∀ p Z : ℝ, fourTests v a l X h w p Z →
        let t := (1-share)*l
        let d := pieceTolerance s e t
        tiltLoss v a t (X-Z) w + 56*d ≤ E+56*e ∧
        bestValue v a l X - 52*h ≤ bestValue v a t (X-Z) + p - 52*d

/-- Deterministic cost of any tested slope and sum over all scales.
No event independence or existence of a joining path is asserted. -/
def TrackingExpense : Prop :=
  ∀ P : TailParameters, P.Valid → P.τ+P.ε ≤ 1 → 1/8 ≤ piecePower P →
    ∀ v : ℝ → ℝ, ConvexOn ℝ univ v → (∀ x, v (-x) = v x) →
    ∀ a w s e E : ℝ, |w| < a → 0 < s → 0 < e → 0 ≤ E →
      let D := pieceBound P v a w s e E
      (∀ l X : ℝ, 0 < l → l ≤ s →
        let h := pieceTolerance s e l
        tiltLoss v a l X w + 56*h ≤ E+56*e →
        ∀ y : ℝ, y = w ∨ y ∈ middleBand v a l X h →
          |y| < a ∧ edgeDist a w*h ≤ 285*edgeDist a y*(E+e) ∧
          width v a (share*l) y (share*h) ≤ 513*(1+E/e)*width v a s w e ∧
          envelope P v a y (share*l) (share*h)/(share*h) ≤ D*(l/s)^(piecePower P)) ∧
      ∀ q : ℝ, 8 ≤ q → ∀ n : ℕ,
        (∑ i ∈ Finset.range n, 4*(D*((1-share)^i)^(piecePower P))^q) ≤ 4000*D^q

def TrackingCost : Prop := TrackingBudget ∧ TrackingExpense

/-- The tracking step is conditional on the four tests. -/
def ScaleTracking : Prop := RelevantScales ∧ TrackingCost

end TetrominoDeposition.Cell
