/-
Le Chen. Tilted maxima over many intervals and the uniform tilt bound. Book, Chapter 16
(P:tt-tilted, L:tt-uniform-tilt).
-/
module

public import TetrominoDeposition.Cell.FixedTailsTarget
public import TetrominoDeposition.Cell.DeficitTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Shells.HistoryJoinTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ)
open Graphical (Counts Time)
open Variables (Scales kappa)

universe u

/-- K_r(p) = r κ(p/b(r))/b(r) (E:tt-K). -/
def gainAt (S : Scales) (v : ℝ → ℝ) (r p : ℝ) : ℝ := r * kappa v (p/S.B r) / S.B r

/-- F_t(h) = max (h d - C(π)) over the paths of duration t from the output
zero: the tilted score less the flat speed term. -/
def excess {Ω : Type*} (N : Ω → Counts) (M : Ω → Cell.Bits) (v : ℝ → ℝ) (h : ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  Cell.scoreFromZero N (Cell.marks ∘ M) .output h 0 t ω - (t:ℝ) * v 0

/-- E:tt-variance. The limsup over r is a threshold which may depend on m. -/
def VarianceBound (α : unitInterval) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ P₀ : ℝ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ m : ℕ, 1 ≤ m → ∃ r₁ : ℝ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
      ∀ (r : Time) (p : ℝ), r₁ ≤ (r:ℝ) → |p| ≤ P₀ →
        let F := excess N M v (p/S.B r) (m*r)
        MemLp F 2 P ∧ variance F P ≤ C * (m:ℝ)^(2-δ) * S.B r ^ 2

/-- E:tt-speed. The number of intervals is chosen before their duration. -/
def MeanLimit (α : unitInterval) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ P₀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ r₁ : ℝ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
      ∀ (r : Time) (p : ℝ), r₁ ≤ (r:ℝ) → |p| ≤ P₀ →
        |(∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P) / (m * S.B r) - gainAt S v r p| ≤ ε

/-- L:tt-uniform-tilt for ordinary histories in any window of the axis, with
either layer at each end. The threshold on r does not depend on M. -/
def TiltBound (α : unitInterval) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ D P₀ ξ : ℝ, 0 < D → 0 < P₀ → 0 < ξ → ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
      let f := Prod.map (Cell.stored N M) (Cell.stored N M)
      ∀ K r e z p : ℝ, M₀ ≤ K → r₀ ≤ r → |p| ≤ P₀ →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (q : History),
          IsLayer none a → IsLayer none b → time a = e → time b = e + K*r →
          q.Across (f w) none a b → |(q.start:ℝ) - z| ≤ D * K * S.B r ^ 2 →
          p * q.displacement / S.B r - q.cost (v 0) ≤
            K * r * kappa v (p/S.B r) + ξ * K * S.B r} ≤ C * Real.exp (-(c*K))

/-- H07 from the common speed, the physical scale, the fixed-time bounds, the
directions, the score deficit, the forward joins and the changes of origin. -/
def TiltedSupply : Prop :=
  AxisShift.{u} → Ring.Joins.{u} → Cell.ScoreDeficit.{u} →
  ∀ α : unitInterval, 0 < (α:ℝ) → ∀ v : ℝ → ℝ, Cell.CommonVelocityOn.{u} α v →
    ∀ S : Scales, S.Physical v → Cell.FixedTailBounds.{u} α v S.B →
      Ring.Join.Directions.{u} α (v 0) S.B →
      VarianceBound.{u} α S v ∧ MeanLimit.{u} α S v ∧ TiltBound.{u} α S v

end TetrominoDeposition.Shells.Tilted
