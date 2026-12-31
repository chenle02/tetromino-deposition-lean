/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ChordGeometryTarget
public import TetrominoDeposition.Cell.DeficitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

structure TailParameters where
  K : ℝ
  ζ : ℝ
  δ : ℝ
  τ : ℝ
  ε : ℝ

structure TailParameters.Valid (P : TailParameters) : Prop where
  hK : 1 ≤ P.K
  hζ : 0 < P.ζ
  hζ' : P.ζ ≤ 1
  hδ : 0 < P.δ
  hτ : 0 < P.τ
  hε : 0 < P.ε
  room : 1/2 + P.δ + P.ε ≤ 1

def durationFactor (P : TailParameters) (s : ℝ) :=
  s^((1:ℝ)/2-P.δ) + P.ζ*s^((1:ℝ)/2+P.δ)

def envelope (P : TailParameters) (v : ℝ → ℝ) (a w s x : ℝ) :=
  P.K * durationFactor P s * (edgeDist a w)^(-P.τ) * (max 1 (width v a s w x))^P.ε

def rootAt (F : ℝ → ℝ) (r : ℝ) := sSup {x | 1 ≤ x ∧ x ≤ r*F x}

def heightScale (P : TailParameters) (v : ℝ → ℝ) (a w s r : ℝ) :=
  rootAt (envelope P v a w s) r

def widthScale (P : TailParameters) (v : ℝ → ℝ) (a w s r : ℝ) :=
  width v a s w (heightScale P v a w s r)

end Chord

open Chord

/-- Deterministic part of E:power-envelope and E:power-ratios.
The last bound gives the tail factor at a multiple of the scale.
The least constant for actual scores is asserted below. -/
def ScaleRatios : Prop :=
  ∀ P : TailParameters, P.Valid → ∀ v : ℝ → ℝ, ConvexOn ℝ univ v →
    (∀ x, v (-x) = v x) → ∀ a w : ℝ, 0 < a → |w| < a →
    let B := envelope P v a w
    let S := heightScale P v a w
    let W := widthScale P v a w
    ∀ s r : ℝ, 1 ≤ s → 1 ≤ r →
      (∀ x k : ℝ, 0 < x → 1 ≤ k →
        1 ≤ B s x ∧ B s x ≤ B s (k*x) ∧ B s (k*x) ≤ k^P.ε * B s x) ∧
      1 ≤ S s r ∧ S s r = r*B s (S s r) ∧
      (∀ x : ℝ, 0 < x → x = r*B s x → x = S s r) ∧
      0 < W s r ∧
      (∀ k : ℝ, 1 ≤ k →
        k*S s r ≤ S s (k*r) ∧ S s (k*r) ≤ k^(1/(1-P.ε))*S s r) ∧
      (∀ T : ℝ, s ≤ T →
        (s/T)^((1:ℝ)/2+P.δ+P.ε) ≤ S s r/S T r ∧
        S s r/S T r ≤ (s/T)^((1:ℝ)/2-P.δ) ∧
        s/T ≤ W s r/W T r ∧ W s r/W T r ≤ S s r/S T r) ∧
      ∀ k q : ℝ, 1 ≤ k → 0 < q →
        (B s (k*S s r)/(k*S s r))^q ≤ r^(-q)*k^(-q*(1-P.ε))

namespace Chord

def isMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (b : ℝ) :=
  1/2 ≤ P.real {ω | X ω ≤ b} ∧ 1/2 ≤ P.real {ω | b ≤ X ω}

def effectiveMass (π q p : ℝ) :=
  if p ≤ π then π*(p/π)^((1:ℝ)-4/q) else p

variable {Ω : Type*} [MeasurableSpace Ω]

def admits (P : Measure Ω) (X : Ω → ℝ) (H : TailParameters) (v : ℝ → ℝ) (a w s q : ℝ) :=
  ∀ x : ℝ, 0 < x → P.real {ω | x < |X ω|} ≤ (envelope H v a w s x / x)^q

def scoreError (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (t : Time) (w : ℝ) (z : ℤ) (ω : Ω) :=
  scoreFromZero N (marks ∘ M) .output w z t ω - (t:ℝ)*velocity P N (marks ∘ M) w

def usable (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (H : TailParameters) (a q : ℝ) :=
  {k : ℝ | 1 ≤ k ∧ ∀ (t : Time), 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
    admits P (scoreError P N M t w z) { H with K := k } (velocity P N (marks ∘ M)) a w t q}

def momentAt (P : Measure Ω) (X : Ω → ℝ) (H : TailParameters)
    (v : ℝ → ℝ) (a w s q : ℝ) :=
  (∃ b, isMedian P X b) ∧
  ∀ b : ℝ, b = 0 ∨ isMedian P X b →
    |b| ≤ 2 * heightScale H v a w s 1 ∧
    Integrable (fun ω => (X ω-b)^2) P ∧
    ∀ r : ℝ, 1 ≤ r →
      let S := heightScale H v a w s r
      let π := r^(-q)
      ∀ A : Set Ω,
        (∫ ω in A, (X ω-b)^2 ∂P) ≤ 12*S^2*effectiveMass π q (P.real A)

end Chord

/-- Conditional form for an arbitrary random variable with the same
tail. The physical score conclusion below supplies the tail. -/
def SmallSetMoment.{v} : Prop :=
  ∀ H : TailParameters, H.Valid → ∀ v : ℝ → ℝ, ConvexOn ℝ univ v →
    (∀ x, v (-x) = v x) → ∀ a w s q : ℝ, 0 < a → |w| < a → 1 ≤ s → 8 ≤ q →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ), AEMeasurable X P → admits P X H v a w s q →
      momentAt P X H v a w s q

/-- At any fixed positive regularization ζ and fixed α > 0, replace
H.K by the least usable constant. Use that constant at every duration,
slope and site. No uniform bound as ζ goes to zero is asserted. -/
def LeastEnvelope.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ H : TailParameters, H.Valid → ∀ a q : ℝ, 0 < a → 8 ≤ q →
        ∃ k, IsLeast (usable P N M H a q) k ∧
          ∀ (t : Time), 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
            momentAt P (scoreError P N M t w z) { H with K := k }
              (velocity P N (marks ∘ M)) a w t q

def ScoreEnvelope.{v} : Prop := ScaleRatios ∧ SmallSetMoment.{v} ∧ LeastEnvelope.{v}

end TetrominoDeposition.Cell
