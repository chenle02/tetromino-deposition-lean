/-
Le Chen. Translation of the marked axis and quiet deterministic cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.Hypotheses
public import TetrominoDeposition.Cell.AxisMotion
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Shells.Selected.PatchSample

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (Tag RecordZ stored)

def offset (d : ℤ) (x : RecordZ) : RecordZ :=
  fun z => x (z.1+d,z.2)

def shiftAxis (d : ℤ) : AxisZ → AxisZ :=
  Prod.map (offset d) (offset d)

def SpatialLaw (μ : Measure AxisZ) : Prop :=
  ∀ d : ℤ, MeasurePreserving (shiftAxis d) μ μ

lemma shift_inverse (X : AxisZ) (d : ℤ) : shiftAxis (-d) (shiftAxis d X) = X := by
  apply Prod.ext <;> funext z <;> simp [shiftAxis,offset,add_assoc]

lemma shift_regular {X : AxisZ} (hX : RegularAxis X) (d : ℤ) :
    RegularAxis (shiftAxis d X) := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  exact ⟨_,_,b ∘ Cell.bitShift d,c ∘ Cell.bitShift d,Graphical.regular_shift hn d,
    Graphical.regular_shift hm d,rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits} {α : unitInterval}

lemma spatial_law (h : MarkedClocks α P N B) :
    SpatialLaw ((P.map (stored N B)).prod (P.map (stored N B))) := by
  intro d
  let Q := P.map (Cell.clocksOf N B)
  have hs : MeasurePreserving Cell.storeField Q (P.map (stored N B)) :=
    ⟨Cell.store_meas,Measure.map_map Cell.store_meas (Cell.clocks_meas h)⟩
  have hm : Measurable (offset d) := Measurable.of_eval fun z => measurable_pi_apply (z.1+d,z.2)
  have hp : MeasurePreserving (offset d) (P.map (stored N B)) (P.map (stored N B)) := by
    refine ⟨hm,?_⟩
    conv_lhs => rw [← hs.map_eq,Measure.map_map hm Cell.store_meas]
    exact (hs.comp (Cell.spatial_law h d)).map_eq
  exact hp.prod hp

lemma quiet_line (h : MarkedClocks α P N B) (t : ℝ) :
    ∀ᵐ ω ∂P.prod P, ∀ z : Tag, ¬ Launch (Prod.map (stored N B) (stored N B) ω) t z := by
  have hr := Selected.half_quiet_ae h (|t|).toNNReal
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr,
    Measure.quasiMeasurePreserving_snd.ae hr] with ω h₁ h₂ z
  unfold Launch
  split
  · exact h₁ z
  · exact h₂ z

end TetrominoDeposition.Shells.Interior
