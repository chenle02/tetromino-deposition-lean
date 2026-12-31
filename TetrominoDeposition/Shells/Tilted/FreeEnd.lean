/-
Le Chen. The two free-end bounds for the marked clocks, for use in H07 and H08. Book,
Chapter 16: `free_upper` is E:tt-compact. `compact_lower` and `flat_tail` (LowerFixed.lean)
are the lower bound E:tt-compact-lower with the allowance M y in place of M + y. All constants
precede the realization.
-/
module

public import TetrominoDeposition.Shells.Tilted.Compact
public import TetrominoDeposition.Shells.Tilted.CompactBlocks
public import TetrominoDeposition.Shells.Tilted.LowerFixed
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.Interior.TwinCuts
public import TetrominoDeposition.Shells.Interior.SpatialLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts)
open Variables (Scales)

universe u

/-- E:tt-compact on any window of the axis, between layers of the form `before`. -/
theorem free_upper {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r a z y : ℝ, 1 ≤ K → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
            |(q.start:ℝ)-z| ≤ D*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
              p*q.displacement/S.W r - q.cost (v 0)/S.B r ≤
                C*(K+y) - |(q.displacement:ℝ)|/S.W r} ≤ C*Real.exp (-y) := by
  obtain ⟨-,t₀,C,c,hC,hc,h⟩ := hF
  obtain ⟨C',r₀,hC',hr₀,hq⟩ := compact.{u} hS (half_pos hc) (levelBound_pos hC (half_pos hc))
    (le_max_left S.t₀ t₀) hD hP
  refine ⟨C',r₀,hC',hr₀,fun Ω _ P _ N M hm => ?_⟩
  have hs := Cell.stored_meas hm
  refine hq (hs.prodMap hs) (clockLawSupply axisShift α Ω P N M hm) ?_
    (uniform_bins hα hS hC hc hm (h Ω P N M hm).1)
  filter_upwards [lineInput.{u}.2.2 α hα Ω P N M hm] with w hw
  exact (lineInput.{u}.2.1 _ hw.1).1

/-- `free_upper` for histories which end in the layer `after`. The final time is
almost surely not a launch time, so the last layer changes neither side. -/
theorem free_upper_slab {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r a z y : ℝ, 1 ≤ K → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.slab a (K*r) (f w) q →
            |(q.start:ℝ)-z| ≤ D*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
              p*q.displacement/S.W r - q.cost (v 0)/S.B r ≤
                C*(K+y) - |(q.displacement:ℝ)|/S.W r} ≤ C*Real.exp (-y) := by
  obtain ⟨C,r₀,hC,hr₀,h⟩ := free_upper.{u} hα hS hF hD hP
  refine ⟨C,r₀,hC,hr₀,fun Ω _ P _ N M hm => ?_⟩
  intro f K r a z y hK hr hy
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (h Ω P N M hm K r a z y hK hr hy)
  have ht : 0 < K*r := mul_pos (zero_lt_one.trans_le hK) (hS.t₀_pos.trans_le (hr₀.trans hr))
  filter_upwards [lineInput.{u}.2.2 α hα Ω P N M hm,Interior.quiet_line hm (a+K*r)]
    with w hw hquiet hbad hgood
  refine hbad fun q hq hz p hp => ?_
  obtain ⟨h₁,hs,he,-,hc⟩ :=
    Interior.twin_trim (v := v 0) (lineInput.{u}.2.1 _ hw.1).1 ht hquiet hq
  have := hgood _ h₁ (by rwa [hs]) p hp
  rwa [hc,History.displacement,he,hs] at this

/-- `free_upper` for n intervals of length r, with the sum of |d_i| retained. -/
theorem free_upper_blocks {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ (n : ℕ) (r a z y : ℝ), 0 < n → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.panel a (n*r) (f w) q →
            |(q.start:ℝ)-z| ≤ D*n*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
              p*q.displacement/S.W r - q.cost (v 0)/S.B r ≤ C*(n+y) -
                (∑ i ∈ Finset.range n,
                  |((Diameter.splicePanel q a r i).displacement:ℝ)|)/S.W r} ≤
            C*Real.exp (-y) := by
  obtain ⟨-,t₀,C,c,hC,hc,h⟩ := hF
  obtain ⟨C',r₀,hC',hr₀,hq⟩ := compact_blocks.{u} hS (half_pos hc)
    (levelBound_pos hC (half_pos hc)) (le_max_left S.t₀ t₀) hD hP
  refine ⟨C',r₀,hC',hr₀,fun Ω _ P _ N M hm => ?_⟩
  have hs := Cell.stored_meas hm
  refine hq (hs.prodMap hs) (clockLawSupply axisShift α Ω P N M hm) ?_
    (uniform_bins hα hS hC hc hm (h Ω P N M hm).1)
  filter_upwards [lineInput.{u}.2.2 α hα Ω P N M hm] with w hw
  exact (lineInput.{u}.2.1 _ hw.1).1

end TetrominoDeposition.Shells.Tilted
