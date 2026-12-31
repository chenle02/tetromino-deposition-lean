/-
Le Chen. T:sh-order, I11c. One set of rules and the probability of the requested addition.
Book, Chapter 20. Adapts Shells.Common.BandMass.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Request
public import TetrominoDeposition.Sh.UprightAddition.Supply

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Insertion
open Common (single ask ask_meas local_meas)

structure Rules {Ω : Type*} [MeasurableSpace Ω] (D : Model Ω)
    (v : ℝ) (read : Reader) (k : Request → Rule) : Prop where
  extract : Extraction read
  speed : 0 ≤ v
  law : ∀ b : Band, 0 < b.span → ∀ o : Origin, D.μ.map (read b o) = localLaw D.μ read b
  change : ∀ r, Admissible D.μ read r → LocalChange D.μ read r (k r)
  fixed : ∀ r, Admissible D.μ read r → FiniteChanges D.P D.f D.μ read k (single r)

variable {Ω : Type*} [MeasurableSpace Ω] {D : Model Ω}
  {A : Payment} {v : ℝ} {read : Reader} {k : Request → Rule} {x u b y W : ℝ} {E : Set AxisZ}

lemma Rules.ask_event (R : Rules D v read k) (hb : 0 < b) (hh : 0 < x)
    (he : Reads (Reaches A v u b W x y) E) :
    MeasurableSet (SuccessAt read (ask u b y W E) (u,0)) ∧
    SuccessAt read (ask u b y W E) (u,0) =ᵐ[D.μ] E ∧
    mass D.μ read (ask u b y W E) = D.μ E := by
  have hm := local_meas (u := u) (y := y) (W := W) R.extract hb
  have hE : MeasurableSet (SuccessAt read (ask u b y W E) (u,0)) :=
    hm (ask_meas he.1)
  have h₁ : ∀ᵐ X ∂D.μ, X ∈ SuccessAt read (ask u b y W E) (u,0) ↔ X ∈ E := by
    rw [← D.pres.map_eq]
    refine (ae_map_iff D.pres.measurable.aemeasurable ?_).mpr ?_
    · exact hE.iff he.1
    filter_upwards [D.reg,D.quiet u,D.quiet (u+b)] with ω hx hl hr
    exact ask_exact R.extract R.speed hh hb he hx.1 (fun z => ⟨hl z,hr z⟩)
  have h₂ := eventuallyEqSet_iff.mpr h₁
  refine ⟨hE,h₂,?_⟩
  unfold mass
  rw [← R.law _ hb (u,0)]
  exact (Measure.map_apply hm (ask_meas (u := u) (b := b) (y := y) (W := W) he.1)).trans
    (measure_congr h₂)

lemma Rules.admissible (R : Rules D v read k) (hb : 0 < b) (hh : 0 < x)
    (he : Reads (Reaches A v u b W x y) E) (hp : 0 < D.μ.real E) :
    Admissible D.μ read (ask u b y W E) := by
  refine ⟨hb,ask_meas he.1,ask_increasing R.speed hh he,?_⟩
  rw [(R.ask_event hb hh he).2.2]
  exact ENNReal.toReal_pos_iff.mp hp |>.1

end TetrominoDeposition.Sh.A3
