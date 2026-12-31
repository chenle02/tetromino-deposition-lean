/-
Le Chen. Paired samples from the marked clocks of the line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Data

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

universe u

lemma sample_data {α : unitInterval} (hline : LineInput.{u}) (hα : 0 < α)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits) (hcl : MarkedClocks α P N B)
    (S : Scales) (hin : Inputs (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B))
      S (Cell.velocity P N (Cell.marks ∘ B))) :
    ∃ D : Data (Ω × Ω),
      D.μ = (P.map (Cell.stored N B)).prod (P.map (Cell.stored N B)) ∧ D.S = S := by
  have hm := Cell.stored_meas hcl
  let D : Data (Ω × Ω) := {
    law := P.prod P
    prob := inferInstance
    read := Prod.map (Cell.stored N B) (Cell.stored N B)
    meas := hm.prodMap hm
    vel := Cell.velocity P N (Cell.marks ∘ B)
    S := S
    input := hin
    support := hline.2.2 α hα Ω P N B hcl
    cut := fun X hX => (hline.2.1 X hX).1 }
  exact ⟨D,(Measure.map_prod_map P P hm hm).symm,rfl⟩

end TetrominoDeposition.Shells.Diameter
