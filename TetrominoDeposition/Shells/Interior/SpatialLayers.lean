/-
Le Chen. The diameter estimate at every deterministic integer centre. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialPrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data PairLayers Wide Layout)

variable {Ω : Type*} [MeasurableSpace Ω] {K : ℝ}

lemma centered_layers (D : Data Ω) (hs : SpatialLaw D.μ) (h : PairLayers D.μ D.S K) :
    CenteredLayers D.μ D.S K := by
  intro ρ δ hρ hδ
  filter_upwards [h ρ δ hρ hδ] with M hM
  filter_upwards [hM] with T hT
  intro a y m ends he
  let b := (M:ℝ)^(-(1:ℝ)/2)*D.B T
  let w := ρ*D.W T
  let l := Layout.pairs (shiftEnds y ends)
  have hf : l.fits 0 (K*D.W T) := by
    intro j
    simpa only [shiftEnds,Int.cast_sub,siteWindow,mem_ofPred_eq] using he j
  have hu := hT a m _ hf
  refine D.uniform (Diameter.wide_joint _ _ _ _ _) hδ.le fun r => ?_
  obtain ⟨A,ha,_⟩ := local_wide a T b w l r
  have hm := (hs y).measurable ha.1
  have hb : D.μ.real (shiftAxis y ⁻¹' A) ≤ δ := by
    rw [measureReal_def,(hs y).measure_preimage ha.1.nullMeasurableSet]
    exact uniform_reads D hu ha
  rw [D.transport hm] at hb
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hx
  exact (ha.2 _ (shift_regular hω.1 y)).mpr (shift_wide y hx)

end TetrominoDeposition.Shells.Interior
