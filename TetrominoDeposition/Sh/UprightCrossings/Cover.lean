/-
Le Chen. T:sh-order, I13e–g. D1. Simultaneous strip tests and conditional success. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Cover.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Comparison
public import TetrominoDeposition.Shells.Lines.Half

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
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  {ν : Measure V} {ε ε' : ℝ} {P P' : (ι → Clock) → V → Prop}

def band (p : Panels) := Region.mk p.a (p.a+p.d*p.r) univ

def Same (p : Panels) (X Y : ι → Clock) := ∀ i, Agree p.band (X i).1 (Y i).1

/-- A measurable sufficient test. It can use all sites in the strip, and
never has to decide the path predicate P on arbitrary input. -/
def Cover (p : Panels) (Θ : Measure (ι → Clock)) (ν : Measure V) (ε : ℝ)
    (P : (ι → Clock) → V → Prop) : Prop :=
  ∃ E : Set ((ι → Clock) × V), MeasurableSet E ∧ (Θ.prod ν).real Eᶜ ≤ ε ∧
    (∀ X Y, p.Same X Y → ∀ x, (X,x) ∈ E ↔ (Y,x) ∈ E) ∧
    ∀ X x, (X,x) ∈ E → P X x

namespace Cover

lemma sure (hm : MeasurableSet {w : (ι → Clock) × V | P w.1 w.2})
    (hl : ∀ X Y, p.Same X Y → ∀ x, P X x ↔ P Y x)
    (hp : ∀ᵐ w ∂Θ.prod ν, P w.1 w.2) : p.Cover Θ ν 0 P :=
  ⟨_,hm,by change ((Θ.prod ν) {a | ¬P a.1 a.2}).toReal ≤ 0; rw [ae_iff.mp hp]; simp,hl,fun _ _ h => h⟩

lemma mono (h : p.Cover Θ ν ε P) (ht : ε ≤ ε') (hp : ∀ X x, P X x → P' X x) :
    p.Cover Θ ν ε' P' := by
  obtain ⟨E,hm,hb,hl,h⟩ := h
  exact ⟨E,hm,hb.trans ht,hl,fun X x he => hp X x (h X x he)⟩

lemma mp (h : p.Cover Θ ν ε P) (hp : ∀ X x, P X x → P' X x) : p.Cover Θ ν ε P' :=
  h.mono le_rfl hp

lemma both [IsProbabilityMeasure Θ] [IsProbabilityMeasure ν]
    (h : p.Cover Θ ν ε P) (h' : p.Cover Θ ν ε' P') :
    p.Cover Θ ν (ε+ε') (fun X x => P X x ∧ P' X x) := by
  obtain ⟨E,hm,hb,hl,h⟩ := h
  obtain ⟨F,hm',hb',hl',h'⟩ := h'
  refine ⟨E ∩ F,hm.inter hm',?_,fun X Y a x =>
    and_congr (hl X Y a x) (hl' X Y a x),fun X x he => ⟨h X x he.1,h' X x he.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hb hb')

lemma all [IsProbabilityMeasure Θ] [IsProbabilityMeasure ν]
    {I : Type} [Fintype I] {R : I → (ι → Clock) → V → Prop}
    (h : ∀ i, p.Cover Θ ν ε (R i)) :
    p.Cover Θ ν (Fintype.card I * ε) (fun X x => ∀ i, R i X x) := by
  choose E hm hb hl hs using h
  refine ⟨⋂ i, E i,.iInter hm,?_,fun X Y a x => ?_,fun X x he i =>
    hs i X x (mem_iInter.mp he i)⟩
  · rw [compl_iInter]
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => hb i).trans ?_)
    simp
  · simp only [mem_iInter]
    exact forall_congr' fun i => hl i X Y a x

lemma first [IsProbabilityMeasure ν] {R : (ι → Clock) → Prop}
    (hm : MeasurableSet {X | R X}) (hl : ∀ X Y, p.Same X Y → (R X ↔ R Y))
    (ha : ∀ᵐ X ∂Θ, R X) : p.Cover Θ ν 0 (fun X _ => R X) :=
  sure (measurable_fst hm) (fun X Y h _ => hl X Y h)
    ((Measure.quasiMeasurePreserving_fst (ν := ν)).ae ha)

lemma half [IsProbabilityMeasure Θ] [IsProbabilityMeasure ν]
    (h : p.Cover Θ ν ε P) {η : ℝ} (he : ε ≤ η/2) :
    ∃ G : Set (ι → Clock), MeasurableSet G ∧ 1-η ≤ Θ.real G ∧
      (∀ X Y, p.Same X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∃ A : Set ((ι → Clock) × V), MeasurableSet A ∧
        ∀ X ∈ G, 1/2 ≤ ν.real {x | (X,x) ∈ A} ∧ ∀ x, (X,x) ∈ A → P X x := by
  obtain ⟨E,hm,hb,hl,hs⟩ := h
  refine ⟨Lines.passing ν Eᶜ,Lines.passing_meas hm.compl,Lines.passing_real hm.compl
    (hb.trans he),fun X Y hXY => Lines.passing_congr fun x => not_congr (hl X Y hXY x),
    E,hm,fun X hX => ⟨?_,hs X⟩⟩
  have h₀ := Lines.passing_success hm.compl hX
  simp only [mem_compl_iff,not_not] at h₀
  have h₁ := ENNReal.toReal_mono (measure_ne_top _ _) h₀
  simpa [measureReal_def,one_div] using h₁
end Cover

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
