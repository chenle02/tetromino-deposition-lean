/-
Le Chen. L:mix-a46, the loss: bounds for all paths of a later time interval are decreasing
tests of the launches. The shortfall of L:mix-a9 and the loss event itself have this form.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LossPanels
public import TetrominoDeposition.Cell.ScaleShortfallReader
public import TetrominoDeposition.Cell.QuietCut

public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Graphical Cell
open Ages (Diagram)
open Ages.Diagram
open Ages.Diagram.Confined (Tracks word word_iff)
open Ages.Insert (tracks_field tracks_add regular_add lift_window)

/-- The launches after the time s, counted from there. -/
@[expose] def laterField (s : Time) (F : ClockField) : ClockField := fun p u => F p (s + u) - F p s

lemma laterField_meas (s : Time) : Measurable (laterField s) := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun u => ?_
  have h (v : Time) : Measurable fun F : ClockField => F p v :=
    (measurable_pi_apply v).comp (measurable_pi_apply p)
  exact (h (s + u)).sub (h s)

/-- Every path on (s, s+T] from the output y to the input x with q launches satisfies Q x y q. -/
def allPaths (s T : Time) (Q : ℤ → ℤ → ℤ → Prop) : Set ClockField :=
  {F | ∀ x y q : ℤ, q ∈ wordWeights T (laterField s F) x y → Q x y q}

lemma allPaths_meas (s T : Time) (Q : ℤ → ℤ → ℤ → Prop) : MeasurableSet (allPaths s T Q) := by
  have h : MeasurableSet {F : ClockField | ∀ x y q : ℤ, q ∈ wordWeights T F x y → Q x y q} :=
    test_forall fun x => test_forall fun y => test_forall fun q =>
      test_imp (wordWeights_meas T x y q) (test_const (Q x y q))
  exact laterField_meas s h

/-- A field that tracks the samples from time 0 tracks them from the time s on. -/
lemma later_tracks {n : Counts} {m : Bits} {F : ClockField} (hn : regular n)
    (hf : ∀ T W, Tracks F n m 0 T 0 W) (s T : Time) (W : ℝ) :
    Tracks (laterField s F) n m s T 0 W := by
  intro i _ e u _
  have h₁ := hf (s + u) |(i:ℝ)| i le_rfl e (s + u) le_rfl
  have h₂ := hf s |(i:ℝ)| i le_rfl e s le_rfl
  simp only [laterField, elapsed, zero_add, add_zero] at h₁ h₂ ⊢
  have h₀ : stream e n m i 0 = 0 := Ages.Insert.stream_zero hn e m i
  omega

/-- The words of the later field are the routes of the samples. -/
lemma later_read {n : Counts} {m : Bits} {F : ClockField} (hn : regular n)
    (hf : ∀ T W, Tracks F n m 0 T 0 W) (s T : Time) (x y : ℤ) :
    wordWeights T (laterField s F) x y = weightsAt n (marks m) s (s + T) x y := by
  ext q
  change (∃ cs, word _ T cs y (Ioc 0 T) x q) ↔ ∃ cs, Graphical.Route n (marks m) s y _ cs x q
  apply exists_congr
  intro cs
  simpa only [add_zero] using
    (word_iff (x := x) (k := q) hn (later_tracks hn hf s T _) (confined_sum cs y) Subset.rfl
      (moved_closed s 0 T))

lemma allPaths_read {n : Counts} {m : Bits} (hn : regular n) {s T : Time}
    {Q : ℤ → ℤ → ℤ → Prop} :
    fieldOf n m ∈ allPaths s T Q ↔
      ∀ x y q : ℤ, q ∈ weightsAt n (marks m) s (s + T) x y → Q x y q := by
  simp only [allPaths, mem_ofPred_eq, later_read hn (fun T W => tracks_field hn m T W)]

/-- If Q is kept by a smaller reward, then the test is decreasing: an added launch only adds paths
with at least the same reward. -/
lemma allPaths_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (hm : MarkedClocks α P N M) (s T : Time)
    {Q : ℤ → ℤ → ℤ → Prop} (hQ : ∀ x y q q', q ≤ q' → Q x y q' → Q x y q) :
    MonotoneByInsertion P α (fun ω => fieldOf (N ω) (M ω)) false (allPaths s T Q) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x y q hw
  rw [later_read hn (fun T W => tracks_field hn (M ω) T W)] at hw
  obtain ⟨cs, hp⟩ := hw
  obtain ⟨cs', q', hle, hp'⟩ := lift_window (z := pt.1) hn hu hq pt.2 (M ω) hp
  refine hQ x y q q' hle (h x y q' ?_)
  rw [later_read (regular_add (z := pt.1) hn hu hq)
    (fun T W => tracks_add hn hu hq pt.2 (M ω) T W)]
  exact ⟨cs', hp'⟩

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma regular_all : ∀ᵐ ω ∂X.law, regular (X.N ω) := regular_ae X.clocks.1

lemma quiet_all (t : Time) : ∀ᵐ ω ∂X.law, ∀ i, ¬ ring (X.N ω) i t :=
  ae_all_iff.2 fun i => quiet_at X.clocks.1 i t

/-- **The loss event is a decreasing test**, for every age interval, set of outputs and level. -/
lemma loss_reads {e t K : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (U : Set ℤ) :
    ReadsAs X (lossOn X e (e + t) U K) false
      (allPaths (X.physical e) (X.physical t) fun _ y q => y ∈ U → K < pathCost X t q) := by
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  have hcost : ∀ q q' : ℤ, q ≤ q' → pathCost X t q' ≤ pathCost X t q := by
    intro q q' h
    have : X.d * q ≤ X.d * q' := mul_le_mul_of_nonneg_left (Int.cast_le.2 h) hd
    simp only [pathCost]
    linarith
  refine ⟨allPaths_meas _ _ _, ?_, allPaths_down X.clocks _ _ fun _ _ q q' h hQ hy =>
    (hQ hy).trans_le (hcost q q' h)⟩
  filter_upwards [regular_all X, quiet_all X (X.physical e)] with ω hn hq
  rw [allPaths_read hn, ← X.physical_add he ht]
  constructor
  · rintro h x y q ⟨cs, hr⟩ hy
    have := h (Ioc (X.physical e) (X.physical (e + t)))
      ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩ y hy x q _
      ((Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).2 ⟨cs, hr, rfl⟩)
    rwa [add_sub_cancel_left] at this
  · intro h w hw x hx y q V hp
    obtain ⟨q', hqq, cs, hr, -⟩ := piece_close X hn hq hw hp
    rw [add_sub_cancel_left]
    exact (h y x q' ⟨cs, hr⟩ hx).trans_le (hcost q q' hqq)

/-- The shortfall of L:mix-a9 on one interval is a decreasing test. -/
lemma shortfall_reads {e s A δ η D : ℝ} {z : ℤ} (he : 0 ≤ e) (hs : 0 ≤ s) :
    ReadsAs X (shortfallOn X e s A δ η D z) false
      (allPaths (X.physical e) (X.physical s) fun x y q => |(y:ℝ) - z| ≤ D * A ^ 2 →
        X.d * q - X.drift * s - s * X.speed 0 + η * |(x:ℝ) - y| / A ≤ -(δ * A)) := by
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  refine ⟨allPaths_meas _ _ _, ?_, allPaths_down X.clocks _ _ fun x y q q' h hQ hy => ?_⟩
  swap
  · have : X.d * q ≤ X.d * q' := mul_le_mul_of_nonneg_left (Int.cast_le.2 h) hd
    linarith [hQ hy]
  filter_upwards [Cell.search_event X.clocks.1] with ω hω
  have hn := hω.1
  have hle : X.physical e ≤ X.physical (e + s) := X.physical_mono (by linarith)
  rw [allPaths_read hn.1, ← X.physical_add he hs]
  constructor
  · intro h x y q hq hy
    have hbot : Cell.passage (X.N ω) (marks (X.B ω)) (X.physical e) (X.physical (e + s)) x y ≠
        ⊥ := fun hb => by simp [Cell.passage_bot.1 hb] at hq
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.1 hbot
    have hqk : q ≤ k := ((Cell.passage_coe hn hle).1 hk.symm).2 hq
    have hscore : X.HasScore e s 0 x y ω (X.d * k - X.drift * s + 0 * ((x:ℝ) - y)) := by
      refine ⟨k, ?_, rfl⟩
      rw [X.slab_start, X.slab_finish he hs]
      exact hk.symm
    have : X.d * q ≤ X.d * k := mul_le_mul_of_nonneg_left (Int.cast_le.2 hqk) hd
    linarith [h x y _ hy hscore]
  · rintro h x y r hy ⟨k, hk, rfl⟩
    rw [X.slab_start, X.slab_finish he hs] at hk
    linarith [h x y k ((Cell.passage_coe hn hle).1 hk).1 hy]

end OneDiagram

end TetrominoDeposition.Mix
