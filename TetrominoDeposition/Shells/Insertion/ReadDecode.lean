/-
Le Chen. S6 insertion. Invert the countable probe map on proper codes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadBits
public import TetrominoDeposition.Shells.Common.PointExt
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

def onCodes (b : Band) (d : {x // Proper b x}) : Probe → Bool := bits b d.val

lemma bits_embedding (b : Band) : MeasurableEmbedding (onCodes b) := by
  have : StandardBorelSpace {x // Proper b x} := (proper_meas b).standardBorel
  have hm : Measurable (onCodes b) := (bits_meas b).comp measurable_subtypeVal
  refine hm.measurableEmbedding ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  change bits b x = bits b y at h
  have h₁ := (bits_le hx hy).mp h.le
  have h₂ := (bits_le hy hx).mp h.ge
  exact Subtype.ext (Common.proper_ext hx hy fun t z => ⟨h₁ t z,h₂ t z⟩)

def decode (b : Band) : (Probe → Bool) → Code :=
  extend (onCodes b) Subtype.val (fun _ => emptyCode)

lemma decode_meas (b : Band) : Measurable (decode b) :=
  (bits_embedding b).measurable_extend measurable_subtypeVal measurable_const

lemma decode_bits {b : Band} {x : Code} (hx : Proper b x) : decode b (bits b x) = x :=
  (bits_embedding b).injective.extend_apply Subtype.val (fun _ => emptyCode) ⟨x,hx⟩

end TetrominoDeposition.Shells.Insertion
