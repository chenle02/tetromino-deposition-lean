/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/PriceCompare.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.PriceRead
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Peak
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.SiteMove
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Lift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts}

/-- For every contact the maximizing site belongs to the allowance.
No measurable choice of a maximizing site is needed. -/
lemma duration_le_positions (hc : Clocks μ N) (t : Time) (n p : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    duration μ N t n p h ≤ positions μ N t n p h := by
  unfold duration positions
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  have hst : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  rw [Gains.count_sum hc hst]
  let E := fun i : ℤ => {w | Gains.atSite (N w) t r.toNNReal n a h i}
  refine le_trans (measure_mono_ae ?_) (measure_iUnion_le E)
  filter_upwards [(depth_and_good hc).2] with w hw he
  obtain ⟨i,hi⟩ := (Gains.peak hw hst n a).1
  refine mem_iUnion.mpr ⟨i,he,?_⟩
  rw [hi]
  exact WithBot.coe_le_coe.mpr (sub_le_self _ (zero_le_one.trans hh))

/-- Both conditions in the per-site event persist under an increase of h. -/
lemma positions_mono (hc : Clocks μ N) (t : Time) (n p : ℕ) :
    Monotone (positions μ N t n p) := by
  intro h H hH
  unfold positions
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
  have hst : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  rw [Gains.count_sum hc hst, Gains.count_sum hc hst]
  refine tsum_le_tsum fun i => measure_mono ?_
  exact fun _ hw => ⟨IntegerContacts.Contact.mono hw.1 hH,
    (WithBot.coe_le_coe.mpr (sub_le_sub_left hH _)).trans hw.2⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
