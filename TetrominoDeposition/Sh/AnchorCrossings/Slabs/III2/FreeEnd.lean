/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofFreeEnd.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.CompactBlocks
public import TetrominoDeposition.Shells.Tilted.FreeEnd

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

/-- E:tt-compact on any window of the axis, between layers of the form `before`. -/
theorem free_upper (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ K r a z y : ℝ, 1 ≤ K → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
            |(q.start:ℝ)-z| ≤ D*K*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
              p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤
                C*(K+y) - |(q.displacement:ℝ)|/S.W r} ≤ C*Real.exp (-y) := by
  obtain ⟨C,c,t₀,hC,hc,_,h⟩ := hF
  obtain ⟨C',r₀,hC',hr₀,hq⟩ := compact.{u} hS (half_pos hc) (levelBound_pos hC (half_pos hc))
    (le_max_left S.t₀ t₀) hD hP
  refine ⟨C',r₀,hC',hr₀,fun Ω _ P _ N M hm => ?_⟩
  have hs := Cell.stored_meas hm
  refine hq (hs.prodMap hs) (clockLawSupply axisShift 1 Ω P N M hm) ?_
    (uniform_bins paths hS hC hc hm (fun _ _ _ _ _ hn _ ht _ hz => (h _ _ _ hn _ ht _ hz).1))
  filter_upwards [lineInput.{u}.2.2 1 zero_lt_one Ω P N M hm] with w hw
  exact (lineInput.{u}.2.1 _ hw.1).1

/-- `free_upper` for n intervals of length r, with the sum of |d_i| retained. -/
theorem free_upper_blocks (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B)
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ C r₀ : ℝ, 0 < C ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
        let f := Prod.map (Cell.stored N M) (Cell.stored N M)
        ∀ (n : ℕ) (r a z y : ℝ), 0 < n → r₀ ≤ r → 0 ≤ y →
          (P.prod P).real {w | ¬ ∀ q : History, Diameter.panel a (n*r) (f w) q →
            |(q.start:ℝ)-z| ≤ D*n*S.W r → ∀ p : ℝ, |p| ≤ P₀ →
              p*q.displacement/S.W r - III2.cost (v 0) q/S.B r ≤ C*(n+y) -
                (∑ i ∈ Finset.range n,
                  |((Diameter.splicePanel q a r i).displacement:ℝ)|)/S.W r} ≤
            C*Real.exp (-y) := by
  obtain ⟨C,c,t₀,hC,hc,_,h⟩ := hF
  obtain ⟨C',r₀,hC',hr₀,hq⟩ := compact_blocks.{u} hS (half_pos hc)
    (levelBound_pos hC (half_pos hc)) (le_max_left S.t₀ t₀) hD hP
  refine ⟨C',r₀,hC',hr₀,fun Ω _ P _ N M hm => ?_⟩
  have hs := Cell.stored_meas hm
  refine hq (hs.prodMap hs) (clockLawSupply axisShift 1 Ω P N M hm) ?_
    (uniform_bins paths hS hC hc hm (fun _ _ _ _ _ hn _ ht _ hz => (h _ _ _ hn _ ht _ hz).1))
  filter_upwards [lineInput.{u}.2.2 1 zero_lt_one Ω P N M hm] with w hw
  exact (lineInput.{u}.2.1 _ hw.1).1

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
