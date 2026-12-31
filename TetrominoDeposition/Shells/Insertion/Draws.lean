/-
Le Chen. S6 insertion. Independent auxiliary draws conditional on a shared input. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Local
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} [Fintype I]

abbrev Seeds (I : Type) := I → unitInterval

def uniforms (I : Type) [Fintype I] : Measure (Seeds I) :=
  Measure.pi (fun _ : I => volume)

def draw (read : Reader) (k : Request → Rule) (r : I → Request)
    (o : I → Origin) (X : AxisZ) (u : Seeds I) : I → Code :=
  fun i => (k (r i)).sample (read (r i).band (o i) X) (u i)

def changed (read : Reader) (k : Request → Rule) (r : I → Request)
    (o : I → Origin) (J : Finset I) (w : AxisZ × Seeds I) : AxisZ :=
  update o J w.1 (draw read k r o w.1 w.2)

/-- Candidate boxes, including different levels in the same box,
can overlap. Disjointness is required only for simultaneous application.
Tests may have extra parameters and may inspect the original record
and the additions together. -/
def Sampling.{u} (read : Reader) (k : Request → Rule) (r : I → Request) : Prop :=
  Measurable (fun w : (I → Origin) × AxisZ × Seeds I =>
    draw read k r w.1 w.2.1 w.2.2) ∧
  (∀ o X, (uniforms I).map (draw read k r o X) =
    Measure.pi (fun i => (k (r i)).add (read (r i).band (o i) X))) ∧
  (∀ J : Finset I, Measurable (fun w : (I → Origin) × AxisZ × (I → Code) =>
    update w.1 J w.2.1 w.2.2) ∧ Measurable (fun w : (I → Origin) × AxisZ × Seeds I =>
      changed read k r w.1 J w.2)) ∧
  ∀ (Y : Type u) [MeasurableSpace Y]
    (g : Y × (I → Origin) × AxisZ × (I → Code) → ℝ≥0∞), Measurable g →
    Measurable (fun w : Y × (I → Origin) × AxisZ =>
      ∫⁻ u, g (w.1,w.2.1,w.2.2,draw read k r w.2.1 w.2.2 u) ∂uniforms I)

end TetrominoDeposition.Shells.Insertion
