/-
Le Chen. L:mix-shell, the test sets of the shells. A bound known on a measurable set of
records of one slab becomes a test of the crop of a shell. In a shell of negative ages the
slab is the shell itself. In a shell of positive ages the origin moves to the outer end of the
shell and the slab starts at zero. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Clocks
public import TetrominoDeposition.Mix.Shell.Readers
public import TetrominoDeposition.Mix.Shell.Turn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Marks Time regular)
open Cell (RecordZ AxisZ Copies stored storeField fieldOf)
open Shells (RegularAxis)
open Shells.Variables (Band side span inner outer radius precision trace_store restore total
  recolour sampled side_meas side_law sample_law)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The age at which the slab of the shell I starts, after the change of origin. -/
def slabStart (I : Band) : ℝ := if I.1 then 0 else inner I

lemma slabStart_nonneg (I : Band) : 0 ≤ slabStart I := by
  unfold slabStart
  split
  exacts [le_rfl, inner_nonneg I]

/-- The half of the field Y on which the shell I is a slab of ages. -/
def facing (I : Band) (Y : AxisZ) : RecordZ :=
  if I.1 then (turnAxis.{v} (X.physical (outer I)) Y).2 else Y.2

/-- What that half shows in the slab, from the crop of the shell. -/
def look (I : Band) (x : RecordZ) : RecordZ :=
  if I.1 then turnCrop.{v} (X.physical (span I)) x else x

lemma look_meas (I : Band) : Measurable (look X I) := by
  unfold look
  split
  exacts [turnCrop_meas _, measurable_id]

/-- The record that L:mix-cost reads for the shell I. -/
def slabRecord (I : Band) (c : ClockSpace.{v}) : Counts × Marks :=
  Cell.modSlab ((onClocks X).N c) (Cell.marks ((onClocks X).B c))
    ((onClocks X).physical (slabStart I)) ((onClocks X).physical (slabStart I + span I))

lemma slabRecord_eq (I : Band) (c : ClockSpace.{v}) : slabRecord X I c =
    slabOf (cropAt (X.physical (slabStart I)) (X.physical (span I))
      (stored (onClocks X).N (onClocks X).B c)) := by
  change Cell.modSlab c.down.1.1 (Cell.marks c.down.1.2) (X.physical (slabStart I))
    (X.physical (slabStart I + span I)) = _
  rw [physical_add X (slabStart_nonneg I) (span_pos I).le]
  exact slab_crop c.down.2.1 _ _ _

/-- **The slab is seen in the crop.** -/
theorem facing_crop (I : Band) {Y : AxisZ} (h : ∀ b, Quiet X (side b Y)) :
    cropAt (X.physical (slabStart I)) (X.physical (span I)) (facing X I Y) =
      look X I (ageHalf X I Y) := by
  obtain ⟨i, k⟩ := I
  cases i with
  | false => rfl
  | true =>
    have e1 : Y.1 = _ := restore (h true).1
    have e2 : Y.2 = _ := restore (h false).1
    have hq : ∀ j, ¬ Graphical.ring (total Y.1) j (X.physical (inner (true, k))) := by
      intro j
      unfold Shells.Variables.inner
      split
      · intro hj
        have : X.physical 0 = 0 := by simp [Diagram.physical]
        exact absurd hj.1 (by rw [this]; exact lt_irrefl _)
      · exact (h true).2.2 _ j
    have k1 := turn_crop.{v} (l := X.physical (span (true, k))) (h true).2.1.1 (h false).2.1.1
      (recolour Y.1) (recolour Y.2) hq
    have z0 : X.physical (slabStart (true, k)) = 0 := by simp [slabStart, Diagram.physical]
    rw [z0]
    change cropAt 0 _ (turnAxis.{v} (X.physical (outer (true, k))) Y).2 =
      turnCrop.{v} _ (cropAt _ _ Y.1)
    rw [physical_outer]
    have e3 : Y = (storeField (fieldOf (total Y.1) (recolour Y.1)),
        storeField (fieldOf (total Y.2) (recolour Y.2))) := Prod.ext e1 e2
    calc _ = cropAt 0 (X.physical (span (true, k)))
          (turnAxis.{v} (X.physical (inner (true, k)) + X.physical (span (true, k)))
            (storeField (fieldOf (total Y.1) (recolour Y.1)),
              storeField (fieldOf (total Y.2) (recolour Y.2)))).2 := by rw [← e3]
      _ = _ := k1
      _ = _ := congrArg (fun x => turnCrop.{v} (X.physical (span (true, k)))
          (cropAt (X.physical (inner (true, k))) (X.physical (span (true, k))) x)) e1.symm

/-- The half has the law of a stored half. -/
lemma facing_law (I : Band) :
    let Q := X.law.map (stored X.N X.B)
    MeasurePreserving (facing X I) (Q.prod Q) Q := by
  have := Cell.stored_prob X.clocks
  intro Q
  unfold facing
  split
  · exact measurePreserving_snd.comp (turnAxis_law X _)
  · exact measurePreserving_snd

lemma onClocks_half :
    (onClocks X).law.map (stored (onClocks X).N (onClocks X).B) = X.law.map (stored X.N X.B) := by
  change (X.law.map (toClock X)).map _ = _
  rw [Measure.map_map (Cell.stored_meas (onClocks X).clocks) (toClock_meas X)]
  refine Measure.map_congr ((toClock_eq X).mono fun ω h => ?_)
  change storeField (fieldOf (toClock X ω).down.1.1 (toClock X ω).down.1.2) = _
  rw [h]
  rfl

variable (A : ℝ → ℝ) (t₀ D : ℝ)

/-- The four samples behind the pair of fields. -/
abbrev fourLaw : Measure ((S × S) × (S × S)) := (X.law.prod X.law).prod (X.law.prod X.law)

/-- One of the two fields after the exchanges L. -/
def assigned (L : List ℕ) (i : Bool) (w : (S × S) × (S × S)) : AxisZ :=
  side i (ageAssign X A t₀ D L (sampled (stored X.N X.B) w))

lemma assigned_law (L : List ℕ) (i : Bool) :
    let Q := X.law.map (stored X.N X.B)
    MeasurePreserving (assigned X A t₀ D L i) (fourLaw X) (Q.prod Q) := by
  have := Cell.stored_prob X.clocks
  exact (side_law _ i).comp
    ((Cell.assignment_law X.clocks (L.map (ageCylinder X A t₀ D))).comp (sample_law X.clocks))

/-- The turned half is again quiet, so its clocks are a point of the clock space. -/
lemma facing_full (I : Band) (L : List ℕ) (i : Bool) :
    ∀ᵐ w ∂fourLaw X, Full (facing X I (assigned X A t₀ D L i w)) := by
  have hp := (facing_law X I).comp (assigned_law X A t₀ D L i)
  refine (quiet_ae X hp ?_).mono fun w h => h.full
  filter_upwards [sound_ae X A t₀ D] with w hw
  have hr := (hw.axis X L i).1
  have key : ∀ Z : AxisZ, RegularAxis Z → Shells.Variables.Trace Z.2 := by
    rintro _ ⟨n, m, b, c, -, hm, rfl⟩
    exact trace_store hm c
  change Shells.Variables.Trace (facing X I (assigned X A t₀ D L i w))
  unfold facing
  split
  exacts [key _ (turnAxis_turned _ hr).1, key _ hr]

/-- **The test family** of a property H of clocks that holds on a measurable set of records with
the stated tail. A field that passes the test of I, n, k has, facing the shell, clocks in H. -/
theorem tests_of {C : ℝ} (hC : 1 ≤ C) (H : Band → ℕ → ℕ → Set ClockSpace.{v})
    (hH : ∀ I n k, ∃ G : Set (Counts × Marks), MeasurableSet G ∧
      (∀ᵐ c ∂(onClocks X).law, slabRecord X I c ∈ G → c ∈ H I n k) ∧
      (onClocks X).law.real {c | slabRecord X I c ∉ G} ≤ C * Real.exp (-precision n k)) :
    ∃ E : Band → ℕ → ℕ → Set RecordZ, Tests X C E ∧
      ∀ᵐ w ∂fourLaw X, ∀ L i I n k,
        ageHalf X I (assigned X A t₀ D L i w) ∈ E I n k →
          ∃ c ∈ H I n k,
            stored (onClocks X).N (onClocks X).B c = facing X I (assigned X A t₀ D L i w) := by
  choose G mG hG tG using hH
  have := Cell.stored_prob X.clocks
  have mE (I : Band) (n k : ℕ) : MeasurableSet (look X I ⁻¹' (slabOf ⁻¹' G I n k)) :=
    look_meas X I (slabOf_meas (mG I n k))
  refine ⟨fun I n k => look X I ⁻¹' (slabOf ⁻¹' G I n k), ⟨hC, mE, fun I n k => ?_⟩, ?_⟩
  · refine le_of_eq_of_le ?_ (tG I n k)
    let Q := X.law.map (stored X.N X.B)
    let T : Set RecordZ := {x | slabOf (cropAt (X.physical (slabStart I)) (X.physical (span I)) x) ∉
      G I n k}
    have mT : MeasurableSet T :=
      ((slabOf_meas.comp (cropAt_meas _ _)) (mG I n k)).compl
    have h1 := ((side_law Q I.1).comp (assigned_law X A t₀ D [] true)).measureReal_preimage
      ((ageCrop_meas X I) (mE I n k)).compl.nullMeasurableSet
    have h2 := ((facing_law X I).comp (assigned_law X A t₀ D [] true)).measureReal_preimage
      mT.nullMeasurableSet
    have h3 : (onClocks X).law.real {c | slabRecord X I c ∉ G I n k} = Q.real T := by
      change _ = (X.law.map (stored X.N X.B)).real T
      rw [← onClocks_half X, map_measureReal_apply (Cell.stored_meas (onClocks X).clocks) mT]
      congr 1
      ext c
      simp only [mem_ofPred_eq, slabRecord_eq, T, mem_preimage]
    rw [h3, ← h2]
    refine h1.symm.trans (measureReal_congr ?_)
    filter_upwards [sound_ae X A t₀ D] with w hw
    refine not_congr ?_
    change slabOf (look X I (ageHalf X I (assigned X A t₀ D [] true w))) ∈ G I n k ↔
      slabOf (cropAt (X.physical (slabStart I)) (X.physical (span I))
        (facing X I (assigned X A t₀ D [] true w))) ∈ G I n k
    rw [facing_crop X I (Y := assigned X A t₀ D [] true w) (hw [] true)]
  · refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ae_all_iff.mpr fun I =>
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ?_
    have hp := (facing_law X I).comp (assigned_law X A t₀ D L i)
    filter_upwards [sound_ae X A t₀ D,
      ae_records X hp.measurable hp.map_eq (facing_full X A t₀ D I L i) (hG I n k)] with w hw hc he
    obtain ⟨c, h1, h2⟩ := hc
    refine ⟨c, h1 ?_, h2⟩
    rw [slabRecord_eq, h2]
    change slabOf (cropAt _ _ (facing X I (assigned X A t₀ D L i w))) ∈ _
    rw [facing_crop X I (Y := assigned X A t₀ D L i w) (hw L i)]
    exact he

end TetrominoDeposition.Mix.Shell
