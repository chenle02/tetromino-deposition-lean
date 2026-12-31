/-
Le Chen. Square IV.2. Recover ordinary clocks from a half record with the correct law and
regular sample paths. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShellsTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Mix.PathCount
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Shells.HistoryJoin.Read
public import TetrominoDeposition.Exchange.OptionsFill

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Shells.Selected Shells.HistoryJoin
open Cell (AxisZ RecordZ)

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [IsProbabilityMeasure P] {R : Measure Λ} [IsProbabilityMeasure R]
  {N : Ω → Counts} {M : Λ → Counts}

lemma marked (h : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  Mix.all_marked h

abbrev record (N : Ω → Counts) := Cell.stored N (fun _ => full)

abbrev halfLaw (P : Measure Ω) (N : Ω → Counts) := P.map (record N)

abbrev axisLaw (P : Measure Ω) (N : Ω → Counts) := (halfLaw P N).prod (halfLaw P N)

lemma record_mp (h : Clocks P N) : MeasurePreserving (record N) P (halfLaw P N) :=
  ⟨Cell.stored_meas (marked h),rfl⟩

/-- The constants obtained using one realization apply on every other one. -/
lemma halfLaw_eq (h : Clocks P N) (k : Clocks R M) : halfLaw P N = halfLaw R M := by
  have hf : Measurable (fun z : Counts × Cell.Bits => Cell.fieldOf z.1 z.2) :=
    Measurable.of_eval fun p => (Cell.stream_measurable p.2).eval
  exact (((Cell.input_law (marked h) (marked k)).comp hf).comp Cell.store_meas).map_eq

lemma axisLaw_eq (h : Clocks P N) (k : Clocks R M) : axisLaw P N = axisLaw R M := by
  unfold axisLaw
  rw [halfLaw_eq h k]

lemma half_prob (h : Clocks P N) : IsProbabilityMeasure (halfLaw P N) :=
  Cell.stored_prob (marked h)

lemma axis_prob (h : Clocks P N) : IsProbabilityMeasure (axisLaw P N) := by
  have := half_prob h
  infer_instance

lemma full_jump {n : Counts} (hn : regular n) (t : Time) (i : ℤ) :
    HalfJump (Cell.storeField (Cell.fieldOf n full)) t (i,true) ↔ ring n i t :=
  by simpa only [full, and_true] using patch_jump hn full t (i,true)

lemma count_regular {x : RecordZ} (hx : GoodHalf x) : regular (count x) := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  rwa [count_store hn]

lemma count_ring {x : RecordZ} (hx : GoodHalf x) (t : Time) (i : ℤ) :
    ring (count x) i t ↔ ∃ e, HalfJump x t (i,e) := by
  obtain ⟨n,b,hn,rfl⟩ := hx
  rw [count_store hn]
  simp only [patch_jump hn]
  exact ⟨fun hr => ⟨_,hr,rfl⟩,fun ⟨_,hr,_⟩ => hr⟩

/-- Regularity is supplied on the sampling space. It is unnecessary to
claim that the set of regular trajectories is measurable on the product
of all evaluations. -/
lemma count_clocks (h : Clocks P N) {X : Λ → RecordZ}
    (hx : MeasurePreserving X R (halfLaw P N)) (hr : ∀ᵐ w ∂R, GoodHalf (X w)) :
    Clocks R (count ∘ X) := by
  have h₁ : Measurable (count ∘ X) := count_meas.comp hx.measurable
  have h₂ : IdentDistrib (record N) X P R :=
    ⟨(record_mp h).measurable.aemeasurable,hx.measurable.aemeasurable,hx.map_eq.symm⟩
  have he : IdentDistrib N (count ∘ X) P R := by
    refine ⟨h.1.aemeasurable,h₁.aemeasurable,?_⟩
    rw [← (h₂.comp count_meas).map_eq]
    apply Measure.map_congr
    filter_upwards [regular_ae h] with w hw
    exact (count_store hw full).symm
  have hd := he.comp (measurable_id.prodMk (measurable_const (a := full)))
  refine (marked_law (marked h) h₁ (measurable_const (a := full)) ?_ hd).1
  filter_upwards [hr] with w hw i
  have hi := count_regular hw i
  exact ⟨hi.1,hi.2.1,hi.2.2.1⟩

lemma count_good (h : Clocks P N) {X : Λ → RecordZ}
    (hx : MeasurePreserving X R (halfLaw P N)) (hr : ∀ᵐ w ∂R, GoodHalf (X w)) :
    ∀ᵐ w ∂R, good (count (X w)) :=
  (depth_and_good (count_clocks h hx hr)).2

end TetrominoDeposition.Sh.AnchorShell
