/-
Le Chen. T:sh-order, I11c. One clock realization for the choice of the height level. Book,
Chapter 20. Adapts Shells.Common.PanelLaw, GainMass and LevelPairs.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Payment
public import TetrominoDeposition.Shells.Common.PanelLaw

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

/-- The common law and the actual clock sample are kept separate.
A simultaneous assertion over paths is tested on the latter. -/
structure Model (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  f : Ω → AxisZ
  μ : Measure AxisZ
  probμ : IsProbabilityMeasure μ
  pres : MeasurePreserving f P μ
  reg : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ FiniteSearch (f ω)
  quiet : ∀ t : ℝ, ∀ᵐ ω ∂P, ∀ z, ¬ Launch (f ω) t z

attribute [instance] Model.prob Model.probμ

/-- A2 need only dominate all segments on one full-measure set for each
deterministic slab and pair of bins. The error reader itself is local. -/
def Moment {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (A : Payment)
    (S : Scales) (v : ℝ) : Prop :=
  ∃ rate c C : ℝ, 0 < rate ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
    ∀ a : ℝ, ∀ z i j : ℤ, ∃ Z : AxisZ → ℝ,
      Measurable Z ∧ (Diameter.Region.mk a (a+s) univ).Local Z ∧
      (∀ X, 0 ≤ Z X) ∧
      (∀ᵐ ω ∂M.P, ∀ p, Free.Between S a s z i j (M.f ω) p →
        Real.exp (rate * (score A v p / S.B s)) ≤ Z (M.f ω)) ∧
      Integrable Z M.μ ∧ (∫ X, Z X ∂M.μ) ≤ C * Real.exp (-c * |(i:ℝ)-j|)

/-- The return starts and finishes at one fixed site, with both cuts
before their launches. Thus adjoining returns can be concatenated. -/
def Return (A : Payment) (S : Scales) (v a s : ℝ) (i : ℤ) (R : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Diameter.panel a s X p ∧ p.start = i ∧ p.finish = i ∧
    p.Confined none (siteWindow i (R*S.W s)) ∧ S.B s ≤ score A v p

def Gain (μ : Measure AxisZ) (A : Payment) (S : Scales) (v : ℝ) : Prop :=
  ∃ R p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ a : ℝ, ∀ i : ℤ, ∃ E : Set AxisZ,
      Reads (Return A S v a t i R) E ∧
      (Diameter.Region.mk a (a+t) univ).Local (fun X => X ∈ E) ∧ p ≤ μ.real E

structure Supply (Ω : Type*) [MeasurableSpace Ω] extends Model Ω where
  pay : Payment
  cut : ∀ X, RegularAxis X → Cutting X
  v : ℝ → ℝ
  speed : 0 ≤ v 0
  S : Scales
  physical : S.Physical v
  clocks : Diameter.ClockLaw μ
  gain : Gain μ pay S (v 0)
  free : Moment toModel pay S (v 0)
  uses : Comparison pay μ (v 0)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Supply Ω)

lemma Supply.compare {A B : Set AxisZ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ht : ∀ X, RegularAxis X → X ∈ A → X ∈ B) :
    D.μ.real A ≤ D.μ.real B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [← D.pres.measure_preimage ha.nullMeasurableSet,← D.pres.measure_preimage hb.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [D.reg] with ω hω using ht _ hω.1

lemma Supply.transport {E : Set AxisZ} (h : MeasurableSet E) :
    D.P.real (D.f ⁻¹' E) = D.μ.real E :=
  congrArg ENNReal.toReal (D.pres.measure_preimage h.nullMeasurableSet)

lemma Supply.measures {E F : Set AxisZ} {Q : AxisZ → Prop} (he : Reads Q E) (hf : Reads Q F) :
    D.μ.real E = D.μ.real F := le_antisymm
  (D.compare he.1 hf.1 fun _ h => fun ht => (hf.2 _ h).mpr ((he.2 _ h).mp ht))
  (D.compare hf.1 he.1 fun _ h => fun ht => (he.2 _ h).mpr ((hf.2 _ h).mp ht))

end TetrominoDeposition.Sh.A3
