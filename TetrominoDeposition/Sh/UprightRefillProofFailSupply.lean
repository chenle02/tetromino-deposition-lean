/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Two exterior prices and a measurable union,
following Exchange.OptionsPrices. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFailure
public import TetrominoDeposition.Sh.UprightRefillProofRounding
public import TetrominoDeposition.Exchange.OptionsModelCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open Cell (AxisZ)

def clockLaw {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) : Measure AxisZ :=
  let Q := P.map (Cell.stored N (fun _ => full))
  Q.prod Q

namespace ExteriorPrice

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {D τ ω p r : ℝ}

def small (μ : Measure AxisZ) (Q : Box) (τ : ℝ) (T : Set AxisZ) : Prop :=
  ∀ g : AxisZ → ℝ≥0∞, Measurable g →
    Blind μ (Q.b.1-6*Q.r) (Q.b.1+6*Q.r) (siteWindow Q.b.2 (Q.D*Q.W)) g →
    ∫⁻ X, g X * T.indicator 1 X ∂μ ≤ ENNReal.ofReal τ * ∫⁻ X, g X ∂μ

def alarm (Q : Box) (σ ω : ℝ) (T : Set AxisZ) : Prop :=
  ∀ X, RegularAxis X → FiniteSearch X → ∀ m, good m →
    Films.Sees Q.d.H 0 m X → Q.Fails m σ ω → X ∈ T

lemma single_event (hc : Clocks P N) (hr : 0 < r)
    (h : Calibrated.{u} S D τ ω (1/100) p r) (d : Data) (b : Cut) (J : Bool) :
    let Q : Box := ⟨d,b,r,S.W r,S.B r,D⟩
    ∃ (f : AxisZ → ℤ → ℤ → WithBot ℝ) (T : Set AxisZ), MeasurableSet T ∧
      (∀ X, RegularAxis X → FiniteSearch X →
        AtFaces d.H (b.1-6*r) (12*r) X (rewards d.list) J (f X)) ∧
      (∀ X, RegularAxis X → Bad (b.1-6*r) (12*r) b.2 (D*S.W r) ((D-1)*S.W r)
        (2*p*S.B r) (ω*S.W r) (r/100) (pairPrice (f X)) X → X ∈ T) ∧
      small (clockLaw P N) Q τ T := by
  obtain ⟨f,hf,hfo,hfm⟩ := priceSupply (Box.listOf d J) d.H (b.1-6*r) (b.1+6*r)
  have e : b.1-6*r+12*r = b.1+6*r := by ring
  obtain ⟨T,hT,hT1,hT2⟩ := fail_given (Mix.ZeroTails.all_sticky hc)
    (by positivity : 0 ≤ 12*r) f (fun i _ k _ =>
      ⟨fun c => hf c i k,fun X Y hX hY he => congrFun (congrFun
        (hfo.of_univ X Y hX hY (by rwa [e] at he)) i) k⟩)
    (fun m ends => h b.1 b.2 m ends Ω P N hc)
  rw [e] at hT2
  rw [show 1/100*r = r/100 by ring] at hT1
  refine ⟨f,T,hT,?_,hT1,hT2⟩
  intro X hX hF
  unfold AtFaces
  rw [e]
  cases J <;> exact hfm X hX hF

lemma alerts (hc : Clocks P N) (hr : 0 < r) (hW : 0 < S.W r) (hτ : 0 ≤ τ)
    (h : Calibrated.{u} S D (τ/2) ω (1/100) p r) (d : Data) (b : Cut) :
    let Q : Box := ⟨d,b,r,S.W r,S.B r,D⟩
    Count.Room d.H (6*r) (Slab.whereAt Q) →
    ∃ T : Set AxisZ, MeasurableSet T ∧ alarm Q (2*p) ω T ∧ small (clockLaw P N) Q τ T := by
  intro Q hroom
  choose f T hT hf hbad hb using single_event hc hr h d b
  refine ⟨T true ∪ T false,(hT true).union (hT false),?_,?_⟩
  · intro X hx hF m hm hmX hfail
    obtain ⟨J,hJ⟩ := Slab.detects (Q := Q) (g := fun j => f j X)
      hmX hm hF hroom hW (fun j => hf j X hx hF) hfail
    have hmem := hbad J X hx hJ
    cases J
    · exact Or.inr hmem
    · exact Or.inl hmem
  · exact fun g hg hblind => ModelCount.union_bound hτ hg (hT true)
      (hb true g hg hblind) (hb false g hg hblind)

end ExteriorPrice

end TetrominoDeposition.Sh.Upright.Refill
