/-
Le Chen. T:sh-order, I1. Speed and fluctuation of the upright bar, P:sh-bar with
E:sh-bar-I1 and E:sh-equilibrium-3. Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- g(u) = v_μ(4u)/4 for the given clocks, as in `Speed`. -/
def speed (P : Measure Ω) (N : Ω → Counts) (u : ℝ) : ℝ :=
  Cell.velocity P N (fun _ _ => (1,true)) (4 * u) / 4

/-- m_t(u) = E F_t(u,0). -/
def mean (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) : ℝ :=
  ∫ ω, field N t u 0 ω ∂P

/-- L_t(u) = E|F_t(u,0) - m_t(u)|. -/
def mad (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) : ℝ :=
  ∫ ω, |field N t u 0 ω - mean P N t u| ∂P

/-- J_t(u,j) = E|F_t(u,0) - F_t(u,j)|. -/
def spread (P : Measure Ω) (N : Ω → Counts) (t : Time) (u : ℝ) (j : ℕ) : ℝ :=
  ∫ ω, |field N t u 0 ω - field N t u j ω| ∂P

/-- E:sh-bar-I1. One constant serves all clocks, all ages t ≥ 2 and all real slopes. -/
def SpreadLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ u : ℝ,
      let L := mad P N t u
      let J := spread P N t u
      let l := Real.log (2 + (t : ℝ))
      (∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c * t / (1 + L) ^ 2 → c * j / l ≤ J j * (1 + J j)) ∧
      c * ((t : ℝ) / l) ^ (1 / 4 : ℝ) ≤ 1 + L

/-- The speed claims. `Speed` is the clause that I10b and later units take. The two bounds not in
it are the Lipschitz bound and g(u) ≥ 3/4 + |u|. -/
def SpeedShape : Prop :=
  ∃ g : ℝ → ℝ, Speed.{u} g ∧ (∀ u w : ℝ, |g u - g w| ≤ |u - w|) ∧ ∀ u : ℝ, 3/4 + |u| ≤ g u

/-- E:sh-equilibrium-3 for the bar, on each compact set of slopes and at every age. The constants
depend only on the bound U for the slopes. -/
def Concentration : Prop :=
  ∀ U : ℝ, 0 ≤ U → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ u : ℝ, |u| ≤ U → ∀ t : Time,
        let g := speed P N u
        let r := √((1 + (t : ℝ)) * Real.log (2 + (t : ℝ)))
        0 ≤ t * g - mean P N t u ∧ t * g - mean P N t u ≤ C * r ∧
        ∀ (i : ℤ) (x : ℝ), C * r ≤ x →
          P.real {ω | x < |field N t u i ω - t * g|} ≤
            C * Real.exp (-(c * min (x ^ 2 / (1 + (t : ℝ))) x))

end TetrominoDeposition.Sh.Upright.Growth

namespace TetrominoDeposition.Sh

/-- **I1, P:sh-bar.** -/
def UprightGrowth.{u} : Prop :=
  Upright.Growth.SpreadLower.{u} ∧ Upright.Growth.SpeedShape.{u} ∧
    Upright.Growth.Concentration.{u}

end TetrominoDeposition.Sh
