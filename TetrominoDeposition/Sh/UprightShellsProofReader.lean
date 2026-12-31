/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapter 20. Measurable tests on one
cropped record. Uses the place and read lemmas of Shells.Costs.Forms.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPanel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

open Graphical (Counts Clocks)
open Cell (AxisZ RecordZ stored)
open Sh (full UprightPaths)
open Sh.Upright (SlabBound)

universe u

/-- The same measurable half-record test is used on every realization.
The axes to which the last implication applies need not be independent
of one another. -/
def Reliable (I : Band) (E : Set RecordZ) (err : ℝ) (ok : AxisZ → Prop) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (half P N).real {x | crop I x ∉ E} ≤ err ∧
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (R : Measure Ω') [IsProbabilityMeasure R]
      (Y : Ω' → AxisZ), MeasurePreserving Y R ((half P N).prod (half P N)) →
      (∀ᵐ w ∂R, RegularAxis (Y w) ∧ Clear I (Y w)) →
      ∀ᵐ w ∂R, readHalf I (Y w) ∈ E → ok (Y w)

/-- First crop the stored record, then put it back on the band and
move the origin. Locality of the one-sided slab event lets us evaluate
it on the uncropped sample when both deterministic faces are quiet. -/
lemma on_band (s : Shift.{u}) (paths : UprightPaths.{u})
    {I : Band} {err : ℝ} {test : Counts → Prop} {ok : AxisZ → Prop}
    (input : SlabBound.{u} 1 (span I) err test)
    (transfer : ∀ n X, Graphical.good n → Sh.Upright.Slab.Aligned n X (origin I) →
      test n → ok X) :
    ∃ E, MeasurableSet E ∧ Reliable.{u} I E err ok := by
  obtain ⟨A,ma,la,tail,pass⟩ := input
  let A' := s.counts I ⁻¹' A
  let E := Costs.place I ⁻¹' A'
  have local' : (Costs.slabOf I).Local (fun X => X ∈ A') := s.local_event I la
  have me : MeasurableSet E := Costs.place_meas I (s.measurable I ma)
  refine ⟨E,me,?_⟩
  intro Ω _ P _ N hn
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have : IsProbabilityMeasure (half P N) := Cell.stored_prob hm
  constructor
  · let f := stored N (fun _ => full)
    let Y := Prod.map f f
    have hy : MeasurePreserving f P (half P N) := ⟨Cell.stored_meas hm,rfl⟩
    have hl : MeasurePreserving Y (P.prod P) ((half P N).prod (half P N)) := hy.prod hy
    have hf := (side_law (half P N) I.1).comp hl
    have hr : ∀ᵐ w ∂P.prod P, RegularAxis (Y w) :=
      (AxisShift.quiet_pair hm 0).mono fun _ hw => hw.1
    have hc := (s.recover I paths hn hl hr).1
    have he : MeasurableSet {x | crop I x ∉ E} := (crop_meas I me).compl
    rw [← hf.measureReal_preimage he.nullMeasurableSet]
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (tail (Ω × Ω) (P.prod P) _ hc)
    filter_upwards [AxisShift.quiet_pair hm (left I), AxisShift.quiet_pair hm (right I)]
      with w h₁ h₂ hw hin
    exact hw ((Costs.read_place local' h₁.1 (fun z => ⟨h₁.2 z,h₂.2 z⟩)).mpr hin)
  · intro Ω' _ R _ Y hy hr
    have hg := (s.recover I paths hn hy (hr.mono fun _ hw => hw.1)).2
    filter_upwards [hr,hg] with w hw hg' he
    exact transfer _ _ hg'.1 hg'.2 (pass _ hg'.1 ((Costs.read_place local' hw.1 hw.2).mp he))

/-- Fix the shape and all thresholds before any clock space. -/
def Suite (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (m : ℕ) (E : Tests) : Prop :=
  1 ≤ C ∧ 1 ≤ m ∧ ∀ I n k, MeasurableSet (E I n k) ∧
    Reliable.{u} I (E I n k) (C * Real.exp (-precision n k))
      (Slab S v F ε C m I (precision n k))

lemma suite (s : Shift.{u}) (paths : UprightPaths.{u})
    {S : Scales} {g : ℝ → ℝ} (hg : Dual.Standing S g)
    (hc : Sh.Upright.SlabCosts.{u} S g) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      ∃ F C m E, F.Valid S g B₀ ∧ Suite.{u} S (g 0) F ε C m E := by
  obtain ⟨B,hB,h⟩ := Sh.Upright.Ordinary.smaller hg
  refine ⟨B,hB,?_⟩
  intro ε hε hε'
  obtain ⟨q,l,C,m,hcone,hC,hm,slab⟩ := hc ε ⟨hε,hε'⟩
  obtain ⟨F,hf,hq,hl⟩ := h q l hcone
  have select (I : Band) (n k : ℕ) : ∃ E, MeasurableSet E ∧
      Reliable.{u} I E (C * Real.exp (-precision n k))
        (Slab S (g 0) F ε C m I (precision n k)) :=
    on_band s paths (slab 1 _ 0 _ (Costs.one_le_span I) (precision_ge n k))
      (fun _ _ => compare paths.geometry hg hcone hf hq hl (by linarith))
  choose E he using select
  exact ⟨F,C,m,E,hf,hC,hm,he⟩

end TetrominoDeposition.Shells.Variables.BarSwap
