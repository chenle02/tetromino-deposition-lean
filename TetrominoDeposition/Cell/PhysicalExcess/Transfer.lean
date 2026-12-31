/-
Le Chen. A countable threshold test for signed excess on deterministic slabs. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.PhysicalScaleRatioShift
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.Probe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical PhysicalScaleRatio

/-- A threshold probe permits larger integer rewards at the same endpoints. -/
def test (v b : ℝ) (l : Time) (z L D e : ℝ) : Set (Counts × Marks) :=
  {r | ∃ x y q : ℤ, probe (initialWindow l) x y q r ∧
    |(y : ℝ) - z| ≤ D * b ^ 2 ∧
    -L ≤ ((q : ℝ) - (l : ℝ) * v) / b ∧
    1 + e < ((x : ℝ) - (y : ℝ)) / b ^ 2}

lemma test_meas (v b : ℝ) (l : Time) (z L D e : ℝ) :
    MeasurableSet (test v b l z L D e) :=
  test_exists fun _ => test_exists fun _ => test_exists fun _ =>
    (probe_meas _ _ _ _).inter (test_const _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {v b z L D e : ℝ} {w l : Time}

lemma test_ae (hm : MarkedClocks α P N M) (hb : 0 < b) :
    physicalExcessSet N M v b w l z L D e =ᵐ[P]
      {ω | resumeAt w (N ω, marks (M ω)) ∈ test v b l z L D e} := by
  filter_upwards [search_event hm.1] with ω hω
  have hg := (((markedRestart.{0}).1 w).2 (N ω) hω.1 (marks (M ω))).1
  constructor
  · rintro ⟨x,y,q,hq,hy,hu,hd⟩
    exact ⟨x,y,q,(probe_iff hg).mpr
      ⟨q,(weightsAt_resume_zero hω.1 w l x y q).mpr hq,le_rfl⟩,hy,hu,hd⟩
  · rintro ⟨x,y,q,hq,hy,hu,hd⟩
    obtain ⟨k,hk,hqk⟩ := (probe_iff hg).mp hq
    exact ⟨x,y,k,(weightsAt_resume_zero hω.1 w l x y k).mp hk,hy,
      hu.trans (div_le_div_of_nonneg_right
        (sub_le_sub (Int.cast_le.mpr hqk) le_rfl) hb.le),hd⟩

/-- Choose the ages using just one model. Only at the end change the model
and translate the physical slab. The real centre remains arbitrary. -/
lemma transfer {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {A : S → Counts} {F : S → Bits}
    (hm : MarkedClocks α P N M) (ha : MarkedClocks α Q A F) (hb : 0 < b) :
    NullMeasurableSet (physicalExcessSet N M v b w l z L D e) P ∧
    P.real (physicalExcessSet N M v b w l z L D e) =
      Q.real (physicalExcessSet A F v b 0 l z L D e) := by
  have ht := test_meas v b l z L D e
  have he := test_ae (w := w) (l := l) (v := v) (z := z) (L := L) (D := D) (e := e) hm hb
  have hrec := (measurable_resumeAt w).comp (hm.1.1.prodMk (marks_meas.comp hm.2.1))
  refine ⟨(hrec ht).nullMeasurableSet.congr he.symm, ?_⟩
  have hi := (input_law hm ha).comp
    (show Measurable (fun r : Counts × Bits => (r.1, marks r.2)) from
      measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have hr := (record_resume_id hm w).trans (hi.trans (record_resume_id ha 0).symm)
  rw [measureReal_def, measureReal_def, measure_congr he, measure_congr (test_ae ha hb)]
  exact congrArg ENNReal.toReal (hr.measure_mem_eq ht)

end TetrominoDeposition.Cell.PhysicalExcess
