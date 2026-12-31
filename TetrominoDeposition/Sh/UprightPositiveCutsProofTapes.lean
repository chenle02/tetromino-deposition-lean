/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. A family version of Exchange.lift_tape and
Exchange.lift_axis. The exceptional samples do not depend on the point of the family. Each
section has the prescribed law, including at deterministic cuts. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofTests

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
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

lemma tapes {f : Cut × Ω → Catalogue} (hf : Measurable f)
    (he : ∀ᵐ w ∂P, ∀ o, f (o,w) ∈ filmSpace) :
    ∃ F : Cut × Ω → Film, Measurable F ∧ ∀ᵐ w ∂P, ∀ o, tape (F (o,w)) = f (o,w) := by
  obtain ⟨D,hD,hd,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let Y := fun z : Cut × Ω => if z.2 ∈ D then tape emptyFilm else f z
  have hY : Measurable Y := Measurable.ite (measurable_snd hd) measurable_const hf
  have hv (z) : Y z ∈ filmSpace := by
    unfold Y
    split
    · exact emptyFilm.property
    next h => exact Classical.byContradiction fun h' => h (hD (fun k => h' (k z.1)))
  refine ⟨fun z => ⟨Y z,hv z⟩,hY.subtype_mk,?_⟩
  have hn : ∀ᵐ w ∂P, w ∉ D := ae_iff.mpr (by simpa using hz)
  exact hn.mono fun _ hw _ => ite_eq_right hw

lemma read_mp (hm : MarkedClocks 1 μ frames flags) {f : Ω → Pair}
    (hf : Measurable f) (hl : MeasurePreserving (read ∘ f) P (law μ))
    (hr : ∀ᵐ w ∂P, Prod.map tape tape (f w) = Prod.map readTape readTape (read (f w))) :
    MeasurePreserving f P (μ.prod μ) := by
  have hg : Prod.map readTape readTape ∘ read =ᵐ[μ.prod μ] Prod.map tape tape := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Exchange.readTape_half hm),
      Measure.quasiMeasurePreserving_snd.ae (Exchange.readTape_half hm)] with w h1 h2
    exact Prod.ext h1 h2
  have he : Prod.map tape tape ∘ f =ᵐ[P] Prod.map readTape readTape ∘ (read ∘ f) := hr
  refine ⟨hf,Exchange.tapes_inj ?_⟩
  rw [Measure.map_map (tape_meas.prodMap tape_meas) hf,Measure.map_congr he,
    ← Measure.map_map (readTape_meas.prodMap readTape_meas) hl.measurable,hl.map_eq,
    ← (read_law hm).map_eq,Measure.map_map (readTape_meas.prodMap readTape_meas)
      (read_law hm).measurable,Measure.map_congr hg]

lemma family (hm : MarkedClocks 1 μ frames flags) {f : Cut × Ω → AxisZ} (hf : Measurable f)
    (hr : ∀ᵐ w ∂P, ∀ o, RegularAxis (f (o,w)))
    (hl : ∀ o, MeasurePreserving (fun w => f (o,w)) P (law μ)) :
    ∃ F : Cut × Ω → Pair, Measurable F ∧
      (∀ o, MeasurePreserving (fun w => F (o,w)) P (μ.prod μ)) ∧
      ∀ᵐ w ∂P, ∀ o, read (F (o,w)) = f (o,w) := by
  have he : ∀ᵐ w ∂P, ∀ o, readTape (f (o,w)).1 ∈ filmSpace ∧
      readTape (f (o,w)).2 ∈ filmSpace := by
    filter_upwards [hr] with w hw
    intro o
    obtain ⟨n,m,b,c,hn,hc,h⟩ := hw o
    rw [h]
    exact ⟨Exchange.readTape_mem hn b,Exchange.readTape_mem hc c⟩
  obtain ⟨u,hu,hu'⟩ := tapes (readTape_meas.comp hf.fst) (he.mono fun _ h o => (h o).1)
  obtain ⟨v,hv,hv'⟩ := tapes (readTape_meas.comp hf.snd) (he.mono fun _ h o => (h o).2)
  let F := fun z => (u z,v z)
  have hF : Measurable F := hu.prodMk hv
  have hread : ∀ᵐ w ∂P, ∀ o, read (F (o,w)) = f (o,w) := by
    filter_upwards [hr,hu',hv'] with w hw h1 h2
    intro o
    have h₁ : tape (u (o,w)) = readTape (f (o,w)).1 := h1 o
    have h₂ : tape (v (o,w)) = readTape (f (o,w)).2 := h2 o
    obtain ⟨n,m,b,c,hn,hc,h⟩ := hw o
    rw [h] at h₁ h₂ ⊢
    exact Prod.ext (Exchange.half_of_tape hn b h₁) (Exchange.half_of_tape hc c h₂)
  refine ⟨F,hF,?_,hread⟩
  intro o
  have hs : Measurable (fun w => F (o,w)) := hF.comp (measurable_const.prodMk measurable_id)
  refine read_mp hm hs ⟨(read_law hm).measurable.comp hs,?_⟩ ?_
  · refine Eq.trans (Measure.map_congr ?_) (hl o).map_eq
    exact hread.mono fun _ h => h o
  · filter_upwards [hread,hu',hv'] with w hw h1 h2
    rw [hw o]
    exact Prod.ext (h1 o) (h2 o)

end TetrominoDeposition.Sh.Upright.Refill.First.Films
