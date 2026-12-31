/-
Le Chen. The event that every score on one interval of time passes a test. Its
law does not depend on the start of the interval, it is read from any record that sees the interval,
and two such events are positively correlated if the tests prefer low scores.
-/
module

public import TetrominoDeposition.Mix.WeakProduct
public import TetrominoDeposition.Ages.ClockCut
public import TetrominoDeposition.Ages.ClockEvent
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix

open Ages Graphical Cell
open Ages (Diagram)
open Ages.Diagram Ages.Diagram.Confined Ages.Insert Cell.ScaleShortfall

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- Each path on (e, e+s] passes the test T, a property of its two ends and its score. -/
def tested (e s : ℝ) (T : ℤ → ℤ → ℝ → Prop) : Set S :=
  {ω | ∀ (x y : ℤ) (q : ℝ), X.HasScore e s 0 x y ω q → T x y q}

lemma tested_record {s : ℝ} (hs : 0 ≤ s) (T : ℤ → ℤ → ℝ → Prop) :
    ∃ U : Set ClockField, MeasurableSet U ∧
      ∀ e : ℝ, 0 ≤ e → tested X e s T =ᵐ[X.law] X.piece e s ⁻¹' U := by
  obtain ⟨R, hm, hr⟩ := (kernel (X := X)).2.2.1 s hs
  refine ⟨{g | ∀ x y k : ℤ, R g x y k → T x y (X.d * k - X.drift * s + 0 * ((x:ℝ) - y))}, ?_,
    fun e he => ?_⟩
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => MeasurableSet.iInter
      fun k => (hm x y k).imp (MeasurableSet.const _)
  filter_upwards [hr e he 0] with ω hω
  simp only [add_zero] at hω
  constructor
  · intro h x y k hk
    exact h x y _ ⟨k, (hω x y k).1 hk, rfl⟩
  · rintro h x y q ⟨k, hk, rfl⟩
    exact h x y k ((hω x y k).2 hk)

lemma tested_law {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (T : ℤ → ℤ → ℝ → Prop) :
    NullMeasurableSet (tested X e s T) X.law ∧
      X.law.real (tested X e s T) = X.law.real (tested X 0 s T) := by
  obtain ⟨U, hU, h⟩ := tested_record X hs T
  have h₁ := (kernel (X := X)).2.1 e he s hs 0
  have h₂ := (kernel (X := X)).2.1 0 le_rfl s hs 0
  simp only [add_zero] at h₁ h₂
  refine ⟨(h₁.aemeasurable_fst.nullMeasurable hU).congr (h e he).symm, ?_⟩
  unfold Measure.real
  rw [measure_congr (h e he), measure_congr (h 0 le_rfl)]
  exact congrArg ENNReal.toReal ((h₁.trans h₂.symm).measure_mem_eq hU)

lemma tested_reads {Y : S → ClockField} {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s)
    (T : ℤ → ℤ → ℝ → Prop) (h : X.Sees Y e s) : X.Reads Y (tested X e s T) := by
  obtain ⟨U, hU, hu⟩ := tested_record X hs T
  obtain ⟨f, hf, hY⟩ := h
  refine ⟨f ⁻¹' U, hf hU, (hu e he).trans ?_⟩
  filter_upwards [hY] with ω hω
  change X.piece e s ω ∈ U ↔ f (Y ω) ∈ U
  rw [hω]
  rfl

lemma tested_past {e s t : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (ht : e + s ≤ t)
    (T : ℤ → ℤ → ℝ → Prop) : X.Reads (X.past t) (tested X e s T) :=
  tested_reads X he hs T (X.past_sees Speed.lineInput he hs ht)

lemma tested_future {e s t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ e) (hs : 0 ≤ s)
    (T : ℤ → ℤ → ℝ → Prop) : X.Reads (X.future t) (tested X e s T) :=
  tested_reads X (h0.trans ht) hs T (X.future_sees Speed.lineInput kernel h0 ht s)

/-- Events before and after a cut are independent. -/
lemma past_future_indep {t : ℝ} {E F : Set S} (hE : X.Reads (X.past t) E)
    (hF : X.Reads (X.future t) F) :
    X.law.real (E ∩ F) = X.law.real E * X.law.real F :=
  hE.indep hF (X.clock_cut Speed.lineInput t).2.2

/-- The test on a record, in physical units. -/
def wordTest (s : ℝ) (T : ℤ → ℤ → ℝ → Prop) : Set ClockField :=
  {F | ∀ x y q : ℤ, q ∈ wordWeights (X.physical s) F x y → T x y (X.d * q - X.drift * s)}

lemma wordTest_meas (s : ℝ) (T : ℤ → ℤ → ℝ → Prop) : MeasurableSet (wordTest X s T) :=
  test_forall fun x => test_forall fun y => test_forall fun q =>
    test_imp (wordWeights_meas _ x y q) (test_const _)

variable {T : ℤ → ℤ → ℝ → Prop}

lemma wordTest_down (s : ℝ) (hT : ∀ x y q q', q ≤ q' → T x y q' → T x y q) :
    MonotoneByInsertion X.law X.α (fun ω => fieldOf (X.N ω) (X.B ω)) false (wordTest X s T) := by
  have hm := X.clocks
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x y q hw
  rw [read_field hn] at hw
  obtain ⟨cs, hp⟩ := hw
  obtain ⟨cs', q', hle, hp'⟩ := lift_window (z := pt.1) hn hu hq pt.2 (X.B ω) hp
  have hw' : q' ∈ wordWeights (X.physical s)
      (insertAt pt r.toNNReal (fieldOf (X.N ω) (X.B ω))) x y := by
    rw [tracked (regular_add (z := pt.1) hn hu hq) (tracks_add hn hu hq pt.2 (X.B ω) _)]
    exact ⟨cs', hp'⟩
  have hle' : (q : ℝ) ≤ q' := by exact_mod_cast hle
  exact hT x y _ _ (sub_le_sub_right (mul_le_mul_of_nonneg_left hle' X.d_pos.le) _) (h x y q' hw')

lemma tested_words (s : ℝ) (hT : ∀ x y q q', q ≤ q' → T x y q' → T x y q) :
    tested X 0 s T =ᵐ[X.law] {ω | fieldOf (X.N ω) (X.B ω) ∈ wordTest X s T} := by
  filter_upwards [regular_ae X.clocks.1, (kernel (X := X)).1] with ω hn hg
  replace hg := hg.1
  constructor
  · intro h x y q hw
    rw [read_field hn] at hw
    have hp : passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) x y ≠ ⊥ := fun h0 => by
      rw [passage_bot] at h0
      exact (h0 ▸ hw : q ∈ (∅ : Set ℤ))
    obtain ⟨k, hk, -⟩ := optimal_weight hg bot_le hp
    have hq : (q:ℝ) ≤ k := by
      exact_mod_cast ((passage_coe hg bot_le).1 hk).2 hw
    have := h x y _ ⟨k, by rw [Ages.ScoreSupply.window]; exact hk, rfl⟩
    rw [zero_mul, add_zero] at this
    exact hT x y _ _ (sub_le_sub_right (mul_le_mul_of_nonneg_left hq X.d_pos.le) _) this
  · rintro h x y q ⟨k, hk, rfl⟩
    rw [Ages.ScoreSupply.window] at hk
    rw [zero_mul, add_zero]
    refine h x y k ?_
    rw [read_field hn]
    exact ((passage_coe hg bot_le).1 hk).1

/-- **Association** for two tests that prefer low scores, on the same interval. -/
lemma tested_both {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) {T' : ℤ → ℤ → ℝ → Prop}
    (hT : ∀ x y q q', q ≤ q' → T x y q' → T x y q)
    (hT' : ∀ x y q q', q ≤ q' → T' x y q' → T' x y q) :
    X.law.real (tested X 0 s T) * X.law.real (tested X 0 s T') ≤
      X.law.real (tested X e s fun x y q => T x y q ∧ T' x y q) := by
  rw [(tested_law X he hs _).2, measureReal_congr (tested_words X s hT),
    measureReal_congr (tested_words X s hT')]
  have as := (association X.α S X.law X.N X.B X.clocks).2 Bool false
    (fun b => if b then wordTest X s T else wordTest X s T')
    (fun b => by cases b <;> exact wordTest_meas _ _ _)
    (fun b => by
      cases b
      · exact wordTest_down X s hT'
      · exact wordTest_down X s hT)
  rw [Fintype.prod_bool] at as
  refine as.trans (measureReal_congr ?_ |>.trans_le le_rfl)
  filter_upwards [tested_words X s hT, tested_words X s hT'] with ω h₁ h₂
  constructor
  · intro h x y q hq
    exact ⟨h₁.2 (h true) x y q hq, h₂.2 (h false) x y q hq⟩
  · intro h b
    cases b
    · exact h₂.1 fun x y q hq => (h x y q hq).2
    · exact h₁.1 fun x y q hq => (h x y q hq).1

end TetrominoDeposition.Mix
