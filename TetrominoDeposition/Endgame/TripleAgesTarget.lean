/-
Le Chen. Joint laws at the two ages in L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Triple

/-- The walk and the first gain at zero are read from the same sample. -/
def ageLaw (M : ℕ → Measure MiddleSample) (m : ℕ) : Measure AgeSample :=
  (M m).map (fun s => (s.2.1, s.2.2.1 0))

/-- A fresh interval of duration n, represented on the original clock law.
The row and the gain use the same clocks. The input walk is independent of the clocks. -/
def localFresh {Ω : Type*} (data : LocalData Ω) (a : Ω → Offers.Row) (n : ℕ)
    (w : Ω × Profile ℝ) : FreshSample :=
  (a w.1, w.2, data.gain n 0 w)

end Triple

/-- The age laws, the original walk marginal, the fresh product law
and the physical covariance at every radius on one tail. -/
def TripleAges.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (data : LocalData Ω) (ν : Gaussian.Law) [IsProbabilityMeasure ν]
    (row a : ℕ → Ω → Offers.Row)
    (ρ : ℕ → Measure Offers.Row) [∀ n, IsProbabilityMeasure (ρ n)]
    (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
    (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)],
    let κ := Triple.ageLaw M
    LocalBounds P data ν →
    (∀ᶠ n : ℕ in atTop, AEMeasurable (row n) P ∧ HasLaw (a n) (ρ n) P ∧
      (P.prod ν).map (Triple.localMiddle data (row n) n) = M n ∧
      (P.prod ν).map (Triple.localFresh data (a n) n) = F n) →
    (∀ m, IsProbabilityMeasure (κ m)) ∧ Triple.Ages M F κ ∧
    (∀ᶠ n : ℕ in atTop, (M n).map (fun s => s.2.1) = ν ∧
      (F n).map (fun s => (s.1, s.2.1)) = (ρ n).prod ν) ∧
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, Triple.ageCov κ m r =
      covariance (data.gain m 0) (fun w => (w.2 r - w.2 (-(r : ℤ))) ^ 2) (P.prod ν)

end TetrominoDeposition.Endgame
