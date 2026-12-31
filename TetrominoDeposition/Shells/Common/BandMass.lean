/-
Le Chen. Translate the request and compute its ordinary mass. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.BandRequest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales)

open Insertion

structure Rules {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)
    (read : Reader) (k : Request → Rule) : Prop where
  extract : Extraction read
  quiet : ∀ t : ℝ, ∀ᵐ ω ∂D.P, ∀ z, ¬ Launch (D.f ω) t z
  law : ∀ b : Band, 0 < b.span → ∀ o : Origin, D.μ.map (read b o) = localLaw D.μ read b
  change : ∀ r, Admissible D.μ read r → LocalChange D.μ read r (k r)
  fixed : ∀ r, Admissible D.μ read r → FiniteChanges D.P D.f D.μ read k (single r)

variable {Ω : Type*} [MeasurableSpace Ω] {D : Supply Ω}
  {read : Reader} {k : Request → Rule} {x u b y W : ℝ} {E : Set AxisZ}

lemma Rules.ask_event (R : Rules D read k) (hb : 0 < b) (hh : 0 < x)
    (he : Reads (Reaches (D.v 0) u b W x y) E) :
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
    filter_upwards [D.reg,R.quiet u,R.quiet (u+b)] with ω hx hl hr
    exact ask_exact R.extract D.speed hh hb he hx.1 (fun z => ⟨hl z,hr z⟩)
  have h₂ := eventuallyEqSet_iff.mpr h₁
  refine ⟨hE,h₂,?_⟩
  unfold mass
  rw [← R.law _ hb (u,0)]
  exact (Measure.map_apply hm (ask_meas (u := u) (b := b) (y := y) (W := W) he.1)).trans
    (measure_congr h₂)

lemma Rules.admissible (R : Rules D read k) (hb : 0 < b) (hh : 0 < x)
    (he : Reads (Reaches (D.v 0) u b W x y) E) (hp : 0 < D.μ.real E) :
    Admissible D.μ read (ask u b y W E) := by
  refine ⟨hb,ask_meas he.1,ask_increasing D.speed hh he,?_⟩
  rw [(R.ask_event hb hh he).2.2]
  exact ENNReal.toReal_pos_iff.mp hp |>.1

end TetrominoDeposition.Shells.Common
