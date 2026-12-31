/-
Le Chen. The change of origin lifted to pairs of films. Book, Chapter 16. The stored
axis of the new pair is the shifted axis of the old one, and the law of the pair is kept.
-/
module

public import TetrominoDeposition.Cell.ReadBack
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Cell.Field
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Exchange

open Cell Cell.Chord
open Graphical (Counts regular regular_ae)
open Shells (RegularAxis Launch)

/-- A map which almost surely lands on regular tapes is corrected on a null set. -/
lemma lift_tape {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Catalogue}
    (hm : Measurable X) (he : ∀ᵐ ω ∂P, X ω ∈ filmSpace) :
    ∃ f : Ω → Film, Measurable f ∧ ∀ᵐ ω ∂P, tape (f ω) = X ω := by
  classical
  obtain ⟨D,hD,hd,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let Y : Ω → Catalogue := fun ω => if ω ∈ D then tape emptyFilm else X ω
  have hY : Measurable Y := Measurable.ite hd measurable_const hm
  have hv (ω) : Y ω ∈ filmSpace := by
    unfold Y
    split
    · exact emptyFilm.property
    next h => exact Classical.byContradiction fun k => h (hD k)
  refine ⟨fun ω => ⟨Y ω,hv ω⟩,hY.subtype_mk,?_⟩
  have hn : ∀ᵐ ω ∂P, ω ∉ D := ae_iff.mpr (by simpa using hz)
  exact hn.mono fun _ hw => ite_eq_right hw

/-- Laws on pairs of films are determined by the pair of tapes. -/
lemma tapes_inj {μ ν : Measure (Film × Film)}
    (he : μ.map (Prod.map tape tape) = ν.map (Prod.map tape tape)) : μ = ν := by
  have hm := tape_meas.prodMap tape_meas
  ext E hE
  have hc : (Prod.instMeasurableSpace : MeasurableSpace (Film × Film)) ≤
      MeasurableSpace.comap (Prod.map tape tape) Prod.instMeasurableSpace := by
    refine sup_le ?_ ?_
    · rintro A ⟨A',⟨D,hD,rfl⟩,rfl⟩
      exact ⟨Prod.fst ⁻¹' D,measurable_fst hD,rfl⟩
    · rintro A ⟨A',⟨D,hD,rfl⟩,rfl⟩
      exact ⟨Prod.snd ⁻¹' D,measurable_snd hD,rfl⟩
  replace hE := hc E hE
  obtain ⟨D,hD,rfl⟩ := hE
  rw [← Measure.map_apply hm hD,he,Measure.map_apply hm hD]

/-- The tape read back from a stored half. -/
def readTape (x : RecordZ) : Catalogue := (readCounts x,marks (readBits x))

lemma readTape_meas : Measurable readTape :=
  readCounts_meas.prodMk (marks_meas.comp readBits_meas)

/-- The stored half of a film. -/
def half : Film → RecordZ := stored frames flags

lemma readTape_mem {n : Counts} (hn : regular n) (b : Bits) :
    readTape (storeField (fieldOf n b)) ∈ filmSpace := by
  refine ⟨fun i => ?_,fun _ => rfl⟩
  change readCounts _ i 0 = 0 ∧ Monotone (readCounts _ i) ∧ IsCadlag (readCounts _ i)
  rw [readCounts_store hn]
  exact ⟨(hn i).1,(hn i).2.1,(hn i).2.2.1⟩

lemma half_of_tape {n : Counts} (hn : regular n) (b : Bits) {f : Film}
    (hf : tape f = readTape (storeField (fieldOf n b))) :
    half f = storeField (fieldOf n b) := by
  have h1 : frames f = readCounts (storeField (fieldOf n b)) := congrArg Prod.fst hf
  have h2 : flags f = readBits (storeField (fieldOf n b)) :=
    congrArg (fun r : Catalogue => fun p => (r.2 p).2) hf
  change storeField (fieldOf (frames f) (flags f)) = _
  rw [h1,h2,store_read hn b]

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma readTape_half (hρ : MarkedClocks α ρ frames flags) :
    ∀ᵐ f ∂ρ, readTape (half f) = tape f := by
  filter_upwards [regular_ae hρ.1,sites_unbounded hρ.1] with f hn hu
  rw [tape_eq f]
  change (readCounts (storeField (fieldOf (frames f) (flags f))),
    marks (readBits (storeField (fieldOf (frames f) (flags f))))) = _
  rw [readCounts_store hn,readBits_eq hn hu]

/-- Any measurable change of the axis which preserves its law and keeps regular
axes regular lifts to pairs of films. -/
theorem lift_axis (hρ : MarkedClocks α ρ frames flags) {C : AxisZ → AxisZ}
    (hC : let Q := ρ.map half; MeasurePreserving C (Q.prod Q) (Q.prod Q))
    (hr : ∀ X, RegularAxis X → RegularAxis (C X)) :
    ∃ Φ : Film × Film → Film × Film, MeasurePreserving Φ (ρ.prod ρ) (ρ.prod ρ) ∧
      ∀ᵐ w ∂ρ.prod ρ, Prod.map half half (Φ w) = C (Prod.map half half w) := by
  have hh : Measurable half := stored_meas hρ
  let f : Film × Film → AxisZ := Prod.map half half
  have hf : Measurable f := hh.prodMap hh
  have hrr := readTape_meas.prodMap readTape_meas
  have hreg : ∀ᵐ w ∂ρ.prod ρ, RegularAxis (C (f w)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regular_ae hρ.1),
      Measure.quasiMeasurePreserving_snd.ae (regular_ae hρ.1)] with w h1 h2
    exact hr _ ⟨_,_,_,_,h1,h2,rfl⟩
  have hmem : ∀ᵐ w ∂ρ.prod ρ, readTape (C (f w)).1 ∈ filmSpace ∧
      readTape (C (f w)).2 ∈ filmSpace := by
    filter_upwards [hreg] with w hw
    obtain ⟨n,m,b,c,hn,hm,he⟩ := hw
    rw [he]
    exact ⟨readTape_mem hn b,readTape_mem hm c⟩
  have hg := hC.measurable.comp hf
  obtain ⟨u,hu,hu'⟩ := lift_tape (readTape_meas.comp hg.fst) (hmem.mono fun _ h => h.1)
  obtain ⟨v,hv,hv'⟩ := lift_tape (readTape_meas.comp hg.snd) (hmem.mono fun _ h => h.2)
  refine ⟨fun w => (u w,v w),⟨hu.prodMk hv,tapes_inj ?_⟩,?_⟩
  · have hq : (ρ.prod ρ).map f = (ρ.map half).prod (ρ.map half) :=
      (Measure.map_prod_map ρ ρ hh hh).symm
    have h1 : Prod.map tape tape ∘ (fun w => (u w,v w)) =ᵐ[ρ.prod ρ]
        Prod.map readTape readTape ∘ C ∘ f := by
      filter_upwards [hu',hv'] with w h1 h2
      exact Prod.ext h1 h2
    have h2 : Prod.map readTape readTape ∘ f =ᵐ[ρ.prod ρ] Prod.map tape tape := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (readTape_half hρ),
        Measure.quasiMeasurePreserving_snd.ae (readTape_half hρ)] with w h1 h2
      exact Prod.ext h1 h2
    rw [Measure.map_map (tape_meas.prodMap tape_meas) (hu.prodMk hv),Measure.map_congr h1,
      ← Measure.map_map hrr hg,← Measure.map_map hC.measurable hf,hq,hC.map_eq,← hq,
      Measure.map_map hrr hf,Measure.map_congr h2]
  · filter_upwards [hreg,hu',hv'] with w hw h1 h2
    obtain ⟨n,m,b,c,hn,hm,he⟩ := hw
    change (half (u w),half (v w)) = C (f w)
    simp only [comp_apply] at h1 h2
    rw [he] at h1 h2 ⊢
    exact Prod.ext (half_of_tape hn b h1) (half_of_tape hm c h2)

/-- The change of origin on pairs of films. One law for all shifts. -/
theorem film_shift (hρ : MarkedClocks α ρ frames flags) (a : ℝ) (d : ℤ) :
    ∃ Φ : Film × Film → Film × Film, MeasurePreserving Φ (ρ.prod ρ) (ρ.prod ρ) ∧
      ∀ᵐ w ∂ρ.prod ρ, RegularAxis (Prod.map half half (Φ w)) ∧
        ∀ t i e, Launch (Prod.map half half (Φ w)) t (i,e) ↔
          Launch (Prod.map half half w) (t+a) (i+d,e) := by
  obtain ⟨C,-,hc,hl⟩ := Shells.axisShift.{0}
  obtain ⟨hp,hq⟩ := hl α Film ρ frames flags hρ a d
  obtain ⟨Φ,hΦ,he⟩ := lift_axis hρ hp fun X hX => (hc a d X hX).1
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [he,hq,Measure.quasiMeasurePreserving_fst.ae (regular_ae hρ.1),
    Measure.quasiMeasurePreserving_snd.ae (regular_ae hρ.1)] with w h1 h2 h3 h4
  rw [h1]
  exact ⟨(hc a d _ ⟨_,_,_,_,h3,h4,rfl⟩).1,h2⟩

end TetrominoDeposition.Exchange
