/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Jointly measurable translation into an independent
two-sided axis. The positive half of the original axis cannot launch in the interval read by a
run. At translated time zero the quiet-cut hypothesis applies. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofTapes
public import TetrominoDeposition.Sh.UprightPositiveCutsProofTransfer

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First.Films

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
open Cell (AxisZ Copies RecordZ Catalogue)
open Cell.Chord (Film frames flags tape filmSpace emptyFilm tape_meas)
open Exchange (half axes readTape readTape_meas)
open Shells.Variables (Readers sampled)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

lemma reads {d : Data} {m : Counts} {o : Cut} {U : RecordZ} {Y : AxisZ}
    (h : ∀ t i e, Launch Y t (i,e) ↔ t ≠ 0 ∧
      Launch (Exchange.Early.axis U m full) (t+(o.1-d.H)) (i+o.2,e))
    (hq : (d.atCut m o).Quiet) : Reads (system d m o) Y := by
  intro t i e ht hu
  have hs := admissible hq
  have hz : t+(o.1-d.H) = t - (system d m o).rest := by
    change _ = t - ((d.H:ℝ)-o.1)
    ring
  have hL : Launch (Bar.edgeAxis m) (t - (system d m o).rest) (i+o.2,e) ↔
      Launch (Exchange.Early.axis U m full) (t+(o.1-d.H)) (i+o.2,e) := by
    rw [hz]
    simp only [Launch,ite_eq_right (not_lt.mpr (sub_nonpos.mpr hu.le))]
    rfl
  rw [h,← hL]
  have he := hs.reads t i e ht hu
  refine ⟨fun h₁ => ⟨?_,he.mp h₁⟩,fun h₁ => he.mpr h₁.2⟩
  rintro rfl
  exact AxisShift.no_zero _ _ h₁

lemma shifted_reader (hm : MarkedClocks 1 μ frames flags) (hc : Clocks P N) (d : Data) :
    ∃ F : Cut × Ω × Ω → Pair, Measurable F ∧
      (∀ o, MeasurePreserving (fun w => F (o,w)) (P.prod P) (μ.prod μ)) ∧
      ∀ᵐ w ∂P.prod P, ∀ o, (d.atCut (N w.2) o).Quiet →
        Reads (system d (N w.2) o) (read (F (o,w))) := by
  let h := Cell.stored N (fun _ => full)
  let f := Prod.map h h
  have hn : MarkedClocks 1 P N (fun _ => full) := Mix.ZeroTails.all_sticky hc
  have hp : MeasurePreserving h P (μ.map half) := ⟨Cell.stored_meas hn,records hm hc⟩
  have hr : ∀ᵐ w ∂P.prod P, RegularAxis (f w) :=
    (lineInput.2.2 1 (by norm_num) Ω P N _ hn).mono fun _ hw => hw.1
  obtain ⟨C,hC,hmove,hmp⟩ := axisShift.{u}
  let X := fun z : Cut × Ω × Ω => C (z.1.1-d.H) z.1.2 (f z.2)
  have hx : Measurable X := hC.comp ((measurable_fst.fst.sub measurable_const).prodMk
    (measurable_fst.snd.prodMk ((hp.prod hp).measurable.comp measurable_snd)))
  have hs : ∀ᵐ w ∂P.prod P, ∀ o, RegularAxis (X (o,w)) :=
    hr.mono fun _ hw _ => (hmove _ _ _ hw).1
  have hl (o : Cut) : MeasurePreserving (fun w => X (o,w)) (P.prod P) (law μ) := by
    have hl' := (hmp 1 Ω P N _ hn (o.1-d.H) o.2).1
    rw [records hm hc] at hl'
    exact hl'.comp (hp.prod hp)
  obtain ⟨F,hF,hF',he⟩ := family hm hx hs hl
  refine ⟨F,hF,hF',?_⟩
  filter_upwards [hr,he] with w hw he
  intro o hq
  rw [he o]
  exact reads (U := h w.1) (hmove _ _ _ hw).2 hq

end TetrominoDeposition.Sh.Upright.Refill.First.Films
