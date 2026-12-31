/-
Le Chen. S6 insertion. One measurable law of additions per reference box and event. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.Records
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

structure Request where
  band : Band
  event : Set Code

def localLaw (μ : Measure AxisZ) (read : Reader) (b : Band) :=
  μ.map (read b (0,0))

def mass (μ : Measure AxisZ) (read : Reader) (r : Request) : ℝ≥0∞ :=
  localLaw μ read r.band r.event

def Admissible (μ : Measure AxisZ) (read : Reader) (r : Request) : Prop :=
  0 < r.band.span ∧ MeasurableSet r.event ∧
  (∀ x y, Proper r.band x → Proper r.band y → Extends x y → x ∈ r.event → y ∈ r.event) ∧
  0 < mass μ read r

/-- The output of the kernel is the list of additions. A single uniform
random variable realizes the change. Its realization is the same for
all translates of this reference problem. -/
structure Rule where
  add : Kernel Code Code
  sample : Code → unitInterval → Code

def LocalChange (μ : Measure AxisZ) (read : Reader) (r : Request) (k : Rule) : Prop :=
  IsMarkovKernel k.add ∧ Measurable (uncurry k.sample) ∧
  (∀ x, volume.map (k.sample x) = k.add x ∧ ∀ᵐ d ∂k.add x, Fresh r.band x d) ∧
  ∃ merge : Code → Code → Code, Measurable (uncurry merge) ∧
    (∀ x d, Proper r.band x → Fresh r.band x d → Merged r.band x d (merge x d)) ∧
    let ν := localLaw μ read r.band
    (ν.prod volume).map (fun w : Code × unitInterval => merge w.1 (k.sample w.1 w.2)) =
      ProbabilityTheory.cond ν r.event

/-- An input is read at the translated box, with both marks unchanged. -/
def SuccessAt (read : Reader) (r : Request) (o : Origin) : Set AxisZ :=
  read r.band o ⁻¹' r.event

end TetrominoDeposition.Shells.Insertion
