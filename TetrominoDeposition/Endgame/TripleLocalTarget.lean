/-
Le Chen. Five gain bounds and four whole-path costs for L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalTarget
public import TetrominoDeposition.Endgame.TripleFarTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

variable {Ω : Type*}

/-- The second row, the input walk, the age-n gains and the age-2n gain at zero. -/
def localMiddle (data : LocalData Ω) (row : Ω → Offers.Row) (n : ℕ)
    (w : Ω × Profile ℝ) : MiddleSample :=
  (row w.1, w.2, fun y => data.gain n y w, data.gain (2 * (n : Time)) 0 w)

/-- Whole paths are restricted about their own output, in physical units. -/
def pathLoss (data : LocalData Ω) (n r : ℕ) (w : Ω × Profile ℝ) : CutGain → ℝ
  | .zero => data.loss .path n 0 (r / 8 : ℕ) w
  | .two => data.loss .path (2 * (n : Time)) 0 (r / 8 : ℕ) w
  | .plus => data.loss .path n r (r / 8 : ℕ) w
  | .minus => data.loss .path n (-(r : ℤ)) (r / 8 : ℕ) w

def localFar (data : LocalData Ω) (row : Ω → Offers.Row) (n r : ℕ)
    (w : Ω × Profile ℝ) : FarSample :=
  let p := readEnds r (localMiddle data row n w)
  (p.1, p.2, pathLoss data n r w)

end Triple

/-- From the local estimates at horizon n to the gains and the path cuts
at the common radius. The fresh walk and gain have the same age-n law. -/
def TripleLocal.{u} : Prop :=
  ∀ (b : ℕ → ℝ) (ε : ℝ), 0 < ε → (∀ᶠ n : ℕ in atTop, 1 ≤ b n) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (data : LocalData Ω) (ν : Gaussian.Law) [IsProbabilityMeasure ν]
      (row : ℕ → Ω → Offers.Row)
      (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
      (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)]
      (Λ : ℕ → Measure Triple.FarSample) [∀ n, IsProbabilityMeasure (Λ n)],
    let r := Doubling.radius b ε
    let ω := fun n => (M n).map (Triple.readMiddle (r n))
    let ω' := fun n => (F n).map (Triple.readFresh (r n))
    data.B = b → LocalBounds P data ν →
    (∀ᶠ n : ℕ in atTop, AEMeasurable (row n) P ∧
      (P.prod ν).map (Triple.localMiddle data (row n) n) = M n ∧
      (P.prod ν).map (Triple.localFar data (row n) n (r n)) = Λ n ∧
      (F n).map (fun s => (s.2.1, s.2.2)) = (M n).map (fun s => (s.2.1, s.2.2.1 0))) →
    Triple.Gains ω ω' b ∧ Triple.Cuts r M Λ

end TetrominoDeposition.Endgame
