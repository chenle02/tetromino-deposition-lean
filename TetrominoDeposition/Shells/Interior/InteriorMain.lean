/-
Le Chen. Derive the four interior estimates from the two separate band obligations. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.MiddleCover
public import TetrominoDeposition.Shells.Interior.CloseLimit
public import TetrominoDeposition.Shells.Interior.Separation
public import TetrominoDeposition.Shells.Interior.CylProof
public import TetrominoDeposition.Shells.Interior.SpatialLayers
public import TetrominoDeposition.Shells.Diameter.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

universe u

/-- The main conditional argument. Both band results will be
discharged in the final proof, with all S0 inputs unchanged. -/
theorem interior_main (hf : BandFlow) (ht : BandTransfers.{u}) : ConditionalInterior.{u} := by
  intro hcert hline α hα Ω _ P _ N B hcl g f R μ v S hin hp hu hc
  have hg := Cell.stored_meas hcl
  have hμ : R.map f = μ := (Measure.map_prod_map P P hg hg).symm
  let D : Diameter.Data (Ω × Ω) := {
    law := R
    prob := inferInstance
    read := f
    meas := hg.prodMap hg
    vel := v
    S := S
    input := hin
    support := hline.2.2 α hα Ω P N B hcl
    cut := fun X hX => (hline.2.1 X hX).1 }
  have hq : Quiet D := quiet_line hcl
  have hs : SpatialLaw D.μ := by
    change SpatialLaw (R.map f)
    rw [hμ]
    exact spatial_law hcl
  have h : CrossingTransfer D.μ D.v ∧ SpacingTransfer D.μ D.v := by
    change CrossingTransfer (R.map f) (v 0) ∧ SpacingTransfer (R.map f) (v 0)
    rw [hμ]
    exact ht hcert hline α hα Ω P N B hcl
  have hl : ∀ K, 1 ≤ K → CenteredLayers D.μ D.S K :=
    fun _ hK => centered_layers D hs (D.pair_layers (D.family hK))
  have hm := middle_cover D hf h.1 hq hp hu hl
  have hy := separation D hs hm
  have hz := close_limit D hy h.2 hq hs
  rw [← hμ]
  exact ⟨hm,hy,hz,inside D hq (exterior_test D) hp hc hz hl⟩

end TetrominoDeposition.Shells.Interior
