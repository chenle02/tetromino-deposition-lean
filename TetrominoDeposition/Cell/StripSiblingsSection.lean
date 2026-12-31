/-
Le Chen. Test a sibling on a fresh independent child. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsClip
public import TetrominoDeposition.Cell.StripReplacementPair
public import TetrominoDeposition.Cell.StripRefreshReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {X : Film → Film → Film} {a b l : Time} {v u : SlideList} {Z : Counts × Bits → ℝ}

def insertFirst (X : Film → Film → Film) (p : (Film × Film) × Film) :=
  (X p.1.1 p.2,p.1.2)

lemma insertFirst_mp (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ) :
    MeasurePreserving (insertFirst X) ((ρ.prod ρ).prod ρ) (ρ.prod ρ) :=
  (hx.prod (MeasurePreserving.id ρ)).comp ((left_assoc ρ ρ ρ).comp
    (((MeasurePreserving.id ρ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc ρ ρ ρ)))

lemma sections (hc : MarkedClocks α ρ frames flags) (sep : a+l ≤ b ∨ b+l ≤ a)
    (hz : unchanged ρ (refreshChild b l u) (fun f => Z (frames f,flags f)))
    (v : SlideList) :
    ∀ᵐ p ∂ρ.prod ρ, ∀ᵐ g ∂ρ,
      Z (readChild a l v (refreshChild b l u p.1 p.2) (tape g)) =
        Z (readChild a l v p.1 (tape g)) := by
  have hh := (insertFirst_mp (refreshChild_mp hc a l v)).quasiMeasurePreserving.ae hz
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with p hp
  filter_upwards [hp] with g hg
  rw [readChild_tape,readChild_tape,commute sep]
  exact hg

end StripSiblings

end TetrominoDeposition.Cell
