/-
Le Chen. T:sh-order, I13e–g. D3. Recover the actual new launches from a planted input.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Window
public import TetrominoDeposition.Sh.UprightCrossings.ComposeSteps
public import TetrominoDeposition.Shells.Common.BandRequest

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

open Common (plant blank blank_regular blank_quiet plant_spec QuietEnds)
open Compose (extra extra_eq step_sub)

variable {V : Type} [MeasurableSpace V]
  {q : Strip} {read : Reader} {U : Clock → V → Points} {f : Clock → V → Clock}

def checked (b : Band) (d : Code) := if Proper b d then d else emptyCode

lemma checked_proper (b : Band) (d : Code) : Proper b (checked b d) := by
  unfold checked
  split
  · assumption
  · exact proper_empty b

def source (b : Band) (d : Code) : Clock :=
  ⟨plant 0 (checked b d) blank,
    (plant_spec blank_regular (checked_proper b d) (fun t _ _ => blank_quiet t)).1⟩

lemma source_meas (b : Band) : Measurable (source b) := by
  have hm : Measurable (checked b) := Measurable.ite (proper_meas b) measurable_id measurable_const
  exact measurable_comap_iff.mpr ((Common.plant_meas 0).comp (hm.prodMk (measurable_const (a := blank))))

lemma source_iff {b : Band} {d : Code} (hd : Proper b d) (t : ℝ) (z : Tag) :
    Launch (source b d).1 t z ↔ Holds d t z := by
  have he := (plant_spec (u := 0) blank_regular (checked_proper b d)
    (fun s _ _ => blank_quiet s)).2 t z
  refine he.trans ?_
  rw [or_iff_right (blank_quiet _ _),added_home,checked,ite_eq_left hd]
  exact and_iff_right_of_imp (fun h => (proper_holds hd h).1.1.ne')

def recover (b : Band) (read : Reader) (f : Clock → V → Clock) (d : Code) (x : V) : Code :=
  let Z := source b d
  delta b (read b (0,0) Z.1) (read b (0,0) (f Z x).1)

lemma recover_meas (hr : Extraction read) (hq : 0 < q.d*q.r) (hf : Measurable (uncurry f)) :
    Measurable (uncurry (recover q.band read f)) := by
  have hm : Measurable (fun X : Clock => read q.band (0,0) X.1) :=
    read_meas (q := q.home) hr hq
  have hs : Measurable (fun w : Code × V => source q.band w.1) :=
    (source_meas _).comp measurable_fst
  exact (delta_meas _).comp ((hm.comp hs).prodMk (hm.comp (hf.comp (hs.prodMk measurable_snd))))

omit [MeasurableSpace V] in
lemma recover_proper (hr : Extraction read) (hq : 0 < q.d*q.r)
    (f : Clock → V → Clock) (d : Code) (x : V) : Proper q.band (recover q.band read f d x) :=
  (delta_exact ((hr _ hq).2 (0,0) _ (f (source q.band d) x).2).1).1

lemma recover_iff (hr : Extraction read) (hq : 0 < q.d*q.r) (hc : Change q.home.core U f)
    (d : Code) (x : V) (t : ℝ) (z : Tag) :
    Holds (recover q.band read f d x) t z ↔
      (t,z) ∈ extra (source q.band d) (f (source q.band d) x) := by
  let Z := source q.band d
  unfold recover
  dsimp only
  rw [(delta_exact ((hr q.band hq).2 (0,0) _ (f Z x).2).1).2,
    read_zero hr hq (f Z x),read_zero hr hq Z]
  constructor
  · rintro ⟨⟨ht,hz,hl⟩,hna⟩
    exact ⟨hl,fun h => hna ⟨ht,hz,h⟩⟩
  · intro he
    have hin := (hc.inside Z x).2 (t,z) (step_sub hc Z x he)
    have ht : t ∈ Ioo (0:ℝ) q.band.span := by
      simpa only [home,core,band,zero_add] using hin.1
    exact ⟨⟨ht,home_site.mp hin.2,he.1⟩,fun h => he.2 h.2.2⟩

lemma source_agree (hr : Extraction read) (hq : 0 < q.d*q.r) {X : Clock}
    (hx : QuietEnds 0 q.band.span X.1) :
    Agree q.home.core (source q.band (read q.band (0,0) X.1)).1 X.1 := by
  intro t ht z hz
  rw [source_iff ((hr q.band hq).2 _ _ X.2).1,read_zero hr hq X]
  refine ⟨fun h => h.2.2,fun h => ⟨?_,home_site.mp hz,h⟩⟩
  simpa only [zero_add] using Common.inside_open hx ht h

lemma recover_adds (hr : Extraction read) (hq : 0 < q.d*q.r) (hc : Change q.home.core U f)
    {X : Clock} {x : V} (hx : QuietEnds 0 q.band.span X.1)
    (ha : Adds (U X x) X (f X x)) (t : ℝ) (z : Tag) :
    Holds (recover q.band read f (read q.band (0,0) X.1) x) t z ↔ (t,z) ∈ U X x := by
  let d := read q.band (0,0) X.1
  let Z := source q.band d
  have he : U Z x = U X x := hc.reads Z X (source_agree hr hq hx) x
  have hab : Adds (U Z x) Z (f Z x) := by
    apply hc.adds
    intro p hp w hw
    rw [he] at hp
    exact ha.1 p hp w (((read_zero hr hq X).mp
      ((source_iff ((hr _ hq).2 _ _ X.2).1 _ _).mp hw)).2.2)
  rw [recover_iff hr hq hc,extra_eq hab,he]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
