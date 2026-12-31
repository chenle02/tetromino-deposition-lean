/-
Le Chen. T:sh-order. Strict convexity near zero, the tilted speed estimate and
the limit from a common past for the square, part E3 of P:sh-equilibrium. Book, Chapter 20,
proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorEquilibriumTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Speed

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- H_t^x(0): the physical column at zero for the supported square, from the line of physical
slope x without a floor. -/
def tiltedColumn (N : Ω → Counts) (t : Time) (x : ℝ) (ω : Ω) : ℝ :=
  scoreFromZero N (fun _ _ => (10, false)) .output x 0 t ω

/-- E:sh-equilibrium-U0. The constants are chosen before the clocks, the age and the slope. -/
def TiltedColumnMean : Prop :=
  ∃ γ U C : ℝ, 0 < γ ∧ γ < 1 / 4 ∧ 0 < U ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ t → ∀ x : ℝ, |x| ≤ U →
        let v := velocity P N (fun _ _ => (10, false))
        Integrable (tiltedColumn N t x) P ∧
        ∫ ω, |tiltedColumn N t x ω - t * v x| ∂P ≤ C * (t : ℝ) ^ (1 / 2 - γ)

/-- On [-4a,4a] the function g is strictly convex with a derivative that is Hölder of order β,
and it exceeds g(0) by a positive amount of at most C|u|^(1+β). -/
def StrictHolder (g : ℝ → ℝ) (a β C : ℝ) : Prop :=
  StrictConvexOn ℝ (Icc (-(4 * a)) (4 * a)) g ∧
  (∃ g' : ℝ → ℝ, (∀ x ∈ Icc (-(4 * a)) (4 * a), HasDerivAt g (g' x) x) ∧
    ∀ x ∈ Icc (-(4 * a)) (4 * a), ∀ y ∈ Icc (-(4 * a)) (4 * a),
      |g' x - g' y| ≤ C * |x - y| ^ β) ∧
  ∀ e : ℝ, 0 < |e| → |e| ≤ 4 * a → 0 < g e - g 0 ∧ g e - g 0 ≤ C * |e| ^ (1 + β)

/-- The gradients from the line of slope e and from an independent pinned profile of law ν, on
the same clocks, approach each other at every bond in every finite norm. If ν attains e, the
second field is the stationary one read at age t. -/
def CommonPast (e : ℝ) (ν : Measure (Profile ℝ)) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ∞ → ∀ i : ℤ,
      let D := fun (t : Time) (z : Profile ℝ × Ω) =>
        anchorBond N t e i z.2 - grad (run 1 (N z.2) full 0 z.1 t) i
      (∀ t, MemLp (D t) q (ν.prod P)) ∧ Tendsto (fun t => eLpNorm (D t) q (ν.prod P)) atTop (𝓝 0)

/-- The speed near zero, the uniform tail E:sh-equilibrium-2 for the gradients and the limit from
the common past, all on the same radius a. -/
def AnchorNearZero : Prop :=
  ∃ (a β C c : ℝ) (g : ℝ → ℝ), 0 < a ∧ 0 < β ∧ 0 < C ∧ 0 < c ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = g ∧
        ∀ (t : Time) (e x : ℝ), |e| ≤ a → 1 ≤ x →
          P.real {ω | x < |anchorBond N t e 0 ω|} ≤ C * Real.exp (-(c * x))) ∧
    StrictHolder g a β C ∧
    ∀ e : ℝ, |e| ≤ a → ∃ ν : Measure (Profile ℝ),
      AnchorAttains.{u} e ν ∧ AnchorGain.{u} (g e) ν ∧ CommonPast.{u} e ν

/-- **E3 of P:sh-equilibrium.** -/
def AnchorStrict : Prop :=
  TiltedColumnMean.{u} ∧ AnchorNearZero.{u}

end TetrominoDeposition.Sh
