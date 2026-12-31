/-
Le Chen. T:sh-order, I13e–g. D3. Measurable success, uniform choice after the seeds.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Selection.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.TrialVictory
public import TetrominoDeposition.Sh.UprightCrossings.Reader
public import TetrominoDeposition.Sh.UprightCrossings.ReaderDraw

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  {ν : Measure V} {μ : Measure AxisZ} {M c δ σ H e η : ℝ}

namespace Trials

variable (w : p.Trials μ M ν)
  [MeasurableSpace (Finset p.Idx)] [MeasurableSingletonClass (Finset p.Idx)]

abbrev Draws (p : Panels) (V : Type) := (p.Idx → V) × Finset p.Idx

omit [MeasurableSingletonClass (Finset p.Idx)] in
/-- The probability is taken over the full menu, even when one particular
successful choice is supplied only by existence. -/
lemma chance {ρ : Measure (p.Idx → V)} [IsProbabilityMeasure ρ]
    {B : Set (p.Idx → V)} {A : Set (Draws p V)} {C : ℝ}
    (hc : 2*p.choices.card ≤ C) (hm : MeasurableSet A) (hb : MeasurableSet B)
    (hs : 1/2 ≤ ρ.real B) (ha : ∀ x ∈ B, ∃ F ∈ p.choices, (x,F) ∈ A) :
    1/C ≤ (ρ.prod (Lines.drawn p.choices)).real A := by
  have ht : IsProbabilityMeasure (Lines.drawn p.choices) := Lines.drawn_prob p.choices_nonempty
  have hp : 0 < (p.choices.card:ℝ) := Nat.cast_pos.mpr p.choices_nonempty.card_pos
  have h := Lines.choice_success p.choices_nonempty hm hb (le_refl (ρ B)) ha
  have hx := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hx
  refine le_trans ?_ hx
  calc 1/C ≤ 1/(2*p.choices.card) := one_div_le_one_div_of_le (by positivity) hc
    _ = (1/2:ℝ) * (p.choices.card:ℝ)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

variable [Fintype ι] {k : ℕ}

def checks (A : Set (Clock × Clock × (Fin k → Datum)))
    (F : Finset p.Idx) (i : ι) :
    Set ((ι → Clock) × (Fin k → Datum) × Draws p V) :=
  {v | safe w F (v.1 i) v.2.2.1 ∧
    (v.1 i,act w F (v.1 i) v.2.2.1,v.2.1) ∈ A}

omit [MeasurableSingletonClass (Finset p.Idx)] [Fintype ι] in
lemma checks_meas (fit : p.Fit c M δ) {A : Set (Clock × Clock × (Fin k → Datum))}
    (hA : MeasurableSet A) (F : Finset p.Idx) (i : ι) :
    MeasurableSet (checks w A F i) := by
  have hp : Measurable (fun v : (ι → Clock) × (Fin k → Datum) × Draws p V =>
      (v.1 i,v.2.2.1)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd.snd.fst
  have hm := (change w fit F).meas.comp hp
  exact (hp (Compose.safe_meas (ch w) fit.region_sub F.toList)).inter
    ((hp.fst.prodMk (hm.prodMk measurable_snd.fst)) hA)

lemma success [IsProbabilityMeasure ν] (fit : p.Fit c M δ) (win : p.Wins c δ e H σ)
    (he : 0 < e) (hι : Fintype.card ι ≤ 4)
    {C : ℝ} (hc : 2*p.choices.card ≤ C) {G : Set (ι → Clock)}
    {B : Set ((ι → Clock) × (p.Idx → V))} (hb : MeasurableSet B)
    (hg : ∀ X ∈ G, (∀ i, p.input c (X i).1) ∧ (∀ i j, Agree p.core (X i).1 (X j).1) ∧
      1/2 ≤ (Measure.pi fun _ : p.Idx => ν).real {x | (X,x) ∈ B} ∧
      ∀ x, (X,x) ∈ B → Passed w X x)
    (hk : k ≤ 2) :
    ∃ E : Set ((ι → Clock) × (Fin k → Datum) × Draws p V), MeasurableSet E ∧
      (∀ v ∈ E, ∀ i, let X := v.1 i
        let Y := Reader.draw (act w) X v.2.2
        Adds (Reader.draw (points w) X v.2.2) X Y ∧
          p.succeeds v.2.1 e σ H (Reader.draw (points w) X v.2.2) Y.1) ∧
      ∀ X ∈ G, ∀ z : Fin k → Datum, Allowed p.D δ p.d z →
        1/C ≤ ((Measure.pi fun _ : p.Idx => ν).prod (Lines.drawn p.choices)).real
          {x | (X,z,x) ∈ E} := by
  obtain ⟨A,hm,hA⟩ := p.toStrip.success_reader k e σ H he fit.hr fit.hBr
  let E : Set ((ι → Clock) × (Fin k → Datum) × Draws p V) :=
    ⋃ F : Finset p.Idx, {v | v.2.2.2 = F} ∩ ⋂ i, checks w A F i
  have hE : MeasurableSet E :=
    .iUnion fun F => (measurable_snd.snd.snd (measurableSet_singleton F)).inter
      (.iInter fun i => checks_meas w fit hm F i)
  refine ⟨E,hE,?_,?_⟩
  · intro v hv i
    obtain ⟨F,hF,hv'⟩ := mem_iUnion.mp hv
    change v.2.2.2 = F at hF
    subst F
    obtain ⟨hs,hr⟩ := mem_iInter.mp hv' i
    have hgood := Compose.adds_of_safe (ch w) hs
    exact ⟨hgood,(hA _ _ _ _ hgood).2 hr⟩
  · intro X hX z hz
    obtain ⟨hx,hc',hs,hp⟩ := hg X hX
    refine chance hc (measurable_prodMk_left (measurable_prodMk_left hE))
      (measurable_prodMk_left hb) hs ?_
    intro x h
    obtain ⟨F,hF,hv⟩ := victory w fit win hι hx hc' (hp x h) hk hz
    refine ⟨F,hF,mem_iUnion.mpr ⟨F,rfl,mem_iInter.mpr fun i => ?_⟩⟩
    have ha := Compose.adds_of_safe (ch w) (hv i).1
    exact ⟨(hv i).1,(hA _ _ _ _ ha).1 (hv i).2⟩

end Trials

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
