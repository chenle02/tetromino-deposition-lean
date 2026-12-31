/-
Le Chen. A flat solution and the common physical scale for T:rc-powers. Book, Chapters 15 and
17.
-/
module

public import TetrominoDeposition.Cell.DirectionClosure
public import TetrominoDeposition.Cell.FlatClosure
public import TetrominoDeposition.Cell.ShortfallClosure
public import TetrominoDeposition.Cell.ShortfallSupplyClosure
public import TetrominoDeposition.Ring.Join.Long
public import TetrominoDeposition.Ring.PenaltyBridge.Proof
public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.Crossover

open Graphical Shells.Variables

universe u

/-- The part of T:tt-order used here. The same H occurs in the
variance comparison and the t^(2/3) estimate, with separate cutoffs. -/
def FlatOrder (α : unitInterval) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
    ∀ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H →
      LinePower (fun t : ℝ => variance (fun ω => (H ω 0 t.toNNReal : ℝ)) P)

/-- Construct H on the same physical clocks used later for both tables. -/
theorem line_input {α : unitInterval} (ha : 0 < (α : ℝ))
    {S : Scales} {v : ℝ → ℝ} (phys : S.Physical v)
    (tails : Cell.DirectionBounds.{u} α v S.B)
    (profiles : Cell.TwoProfileBounds.{u} α S.B) (order : FlatOrder.{u} α)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M) :
    LineVarianceInput.{u} α S.B LinePower := by
  obtain ⟨_, ⟨U, hu⟩, read⟩ := Cell.flatConstruction.{u}
  let H := fun ω => Cell.flat U (N ω) (M ω)
  have sol : FlatSolution P N M H := ((read α).2 Ω P N M hm).2.2 U hu |>.1
  obtain ⟨k, K, s, hk, hK, hs, use⟩ :=
    Cell.fixedVariance.{u} α v S.B ha (Cell.Direction.grows phys) tails profiles
  exact ⟨Ω, inferInstance, P, inferInstance, N, M, H, hm, sol,
    ⟨k, K, s, hk, hK, hs, (use Ω P N M hm).2 H sol⟩, order Ω P N M hm H sol⟩

/-- Raise the common threshold to cover the penalty. The strict upper
power and the square root estimate are both needed. -/
theorem ratios {S : Scales} {v : ℝ → ℝ} (phys : S.Physical v)
    {s : ℝ} (hs : S.t₀ ≤ s) :
    Join.Ratios S.B s S.a S.b S.R ∧ Box.firstRatios S.B s S.a S.R := by
  have h := phys.t₀_ge.trans hs
  have pos : ∀ t : ℝ, s ≤ t → 0 < t := fun _ ht => zero_lt_one.trans_le (h.trans ht)
  have hp := fun t ht => phys.pos t (pos t ht)
  have mono : MonotoneOn S.B (Set.Ici s) := phys.mono.mono (fun t ht => pos t ht)
  have r := fun x y hx => phys.ratios x y (hs.trans hx)
  exact ⟨⟨h, phys.a_pos, phys.ab, phys.b_lt, phys.R_ge, hp, mono, r⟩,
    ⟨h, phys.a_pos, phys.R_ge, hp, mono, fun x y hx hy =>
      ⟨(r x y hx hy).1, (r x y hx hy).2.2⟩⟩⟩

end TetrominoDeposition.Ring.Crossover
