/-
Le Chen. Kernel input, fourth clause: two score thresholds on the same slab, at any two
slopes, are positively associated. A threshold is an increasing event of the clock field, by
the route lift, and Cell.association applies. Book, Chapter 14. Part of the proof of
KernelSupply (Ages/InputTarget.lean).
-/
module

public import TetrominoDeposition.Ages.InsertRoute
public import TetrominoDeposition.Cell.AssociationClosure
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.ScoreChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell Confined _root_.TetrominoDeposition.Ages.Insert

universe v

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- A score threshold read from the field: some word into site zero beats s. -/
def scoreSet (d c r s : ℝ) (T : Time) : Set ClockField :=
  {F | ∃ x q : ℤ, q ∈ wordWeights T F x 0 ∧ s < d * ((q:ℝ) + c * x) - r}

lemma scoreSet_meas (d c r s : ℝ) (T : Time) : MeasurableSet (scoreSet d c r s T) :=
  test_exists fun x => test_exists fun q => both (wordWeights_meas T x 0 q) (test_const _)

/-- The threshold event increases when one launch is inserted. -/
lemma scoreSet_up {d c r s : ℝ} (hd : 0 < d) (T : Time) :
    MonotoneByInsertion X.law X.α (fun ω => fieldOf (X.N ω) (X.B ω)) true
      (scoreSet d c r s T) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (0:ℝ) < t)
  have hu : (0 : Time) < t.toNNReal := Real.toNNReal_pos.mpr ht
  filter_upwards [regular_ae X.clocks.1,
    ae_all_iff.mpr fun i => quiet_at X.clocks.1 i t.toNNReal] with ω hn hq
  simp only [↓reduceIte]
  rintro ⟨x, q, ⟨cs, hw⟩, hs⟩
  have hr := (word_iff hn (tracks_field hn (X.B ω) T _) (confined_sum cs 0) Subset.rfl
    (moved_closed 0 0 T)).mp hw
  obtain ⟨cs', q', hqq, hr'⟩ := lift_window (z := pt.1) hn hu hq pt.2 (X.B ω) hr
  have hw' := (word_iff (regular_add hn hu hq) (tracks_add hn hu hq pt.2 (X.B ω) T _)
    (confined_sum cs' 0) Subset.rfl (moved_closed 0 0 T)).mpr hr'
  refine ⟨x, q', ⟨cs', hw'⟩, ?_⟩
  have : (q:ℝ) ≤ q' := by exact_mod_cast hqq
  nlinarith

/-- On a regular sample the words of the field from time zero are the routes
on the slab of duration p started at zero. -/
lemma wordWeights_zero {ω : Ω} (hn : regular (X.N ω)) (p : ℝ) (x : ℤ) :
    wordWeights (X.physical p) (fieldOf (X.N ω) (X.B ω)) x 0 =
      weightsAt (X.N ω) (marks (X.B ω)) (X.slab 0 p).val.1 (X.slab 0 p).val.2 x 0 := by
  have e1 : (X.slab 0 p).val.1 = 0 + 0 := by
    simp [slab, moveWindow, initialWindow, physical]
  have e2 : (X.slab 0 p).val.2 = 0 + X.physical p := by
    simp [slab, moveWindow, initialWindow, physical]
  rw [e1, e2]
  ext q
  constructor
  · rintro ⟨cs, hw⟩
    exact ⟨cs, by simpa only [add_zero] using (word_iff hn (tracks_field hn (X.B ω) _ _)
      (confined_sum cs 0) Subset.rfl (moved_closed 0 0 _)).mp hw⟩
  · rintro ⟨cs, hr⟩
    exact ⟨cs, (word_iff hn (tracks_field hn (X.B ω) _ _) (confined_sum cs 0) Subset.rfl
      (moved_closed 0 0 _)).mpr (by simpa only [add_zero] using hr)⟩

lemma lt_scale {d s r a : ℝ} (hd : 0 < d) : s < d * a - r ↔ (s + r) / d < a := by
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- Almost surely, a score threshold is the field event `scoreSet`. -/
lemma score_event (h : LineInput.{v}) (p u s : ℝ) :
    ∀ᵐ ω ∂X.law, (s < X.score 0 p u 0 ω ↔
      fieldOf (X.N ω) (X.B ω) ∈ scoreSet X.d (u / X.d) (X.drift * p) s (X.physical p)) := by
  filter_upwards [X.kernel_search] with ω hω
  obtain ⟨U, -, hU⟩ := h.1
  have hd := X.d_pos
  have hpass := (hU (X.N ω) hω.1 (marks (X.B ω))).2 _ _ (X.slab 0 p).property 0
  have hfin := (finite_choices (b := marks (X.B ω)) (z := 0) (w := X.slab 0 p)
    (side := .output) hω.1 hω.2).image (pay .output (u / X.d))
  obtain ⟨q0, hq0, -⟩ := zero_choice hω.1 (marks (X.B ω)) 0 (X.slab 0 p) .output
  have hne : (pay .output (u / X.d) ''
      choices (X.N ω) (marks (X.B ω)) 0 (X.slab 0 p) .output).Nonempty :=
    ⟨_, mem_image_of_mem _ hq0⟩
  simp only [score, lineScore]
  rw [lt_scale hd, lt_csSup_iff hfin.bddAbove hne, exists_mem_image]
  constructor
  · rintro ⟨⟨i, q⟩, hc, hs⟩
    simp only [choices, EndFixed.start, EndFixed.finish, zero_add] at hc
    refine ⟨i, q, ?_, ?_⟩
    · rw [X.wordWeights_zero hω.1.1]
      exact (((hpass.2.2.1 i).2.1 q).mp hc).1
    · rw [← lt_scale hd] at hs
      simpa [pay, EndFixed.start, EndFixed.finish] using hs
  · rintro ⟨x, q, hq, hs⟩
    rw [X.wordWeights_zero hω.1.1] at hq
    have hb : passage (X.N ω) (marks (X.B ω)) (X.slab 0 p).val.1 (X.slab 0 p).val.2 x 0 ≠ ⊥ :=
      fun hb => ((hpass.2.2.1 x).1.mp hb ▸ hq : q ∈ (∅ : Set ℤ))
    obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp hb
    have hg := ((hpass.2.2.1 x).2.1 q').mp hq'.symm
    have hle : (q:ℝ) ≤ q' := by exact_mod_cast hg.2 hq
    refine ⟨(x, q'), ?_, ?_⟩
    · simp only [choices, EndFixed.start, EndFixed.finish, zero_add]
      exact hq'.symm
    · rw [← lt_scale hd]
      simp only [pay, EndFixed.start, EndFixed.finish, zero_add, Int.cast_zero, sub_zero]
      nlinarith

/-- Clause 4 of `KernelInput`, at any two slopes. -/
lemma kernel_assoc (h : LineInput.{v}) (p u v s t : ℝ) :
    X.law.real {ω | s < X.score 0 p u 0 ω} * X.law.real {ω | t < X.score 0 p v 0 ω} ≤
      X.law.real {ω | s < X.score 0 p u 0 ω ∧ t < X.score 0 p v 0 ω} := by
  let A := scoreSet X.d (u / X.d) (X.drift * p) s (X.physical p)
  let C := scoreSet X.d (v / X.d) (X.drift * p) t (X.physical p)
  obtain ⟨-, hassoc⟩ := association X.α Ω X.law X.N X.B X.clocks
  have key := hassoc Bool true (fun i => bif i then A else C)
    (fun i => by cases i <;> exact scoreSet_meas _ _ _ _ _)
    (fun i => by cases i <;> exact X.scoreSet_up X.d_pos _)
  rw [Fintype.prod_bool] at key
  have hu := X.score_event h p u s
  have hv := X.score_event h p v t
  have e1 : X.law.real {ω | s < X.score 0 p u 0 ω} =
      X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈ A} :=
    measureReal_congr (eventuallyEqSet_iff.mpr hu)
  have e2 : X.law.real {ω | t < X.score 0 p v 0 ω} =
      X.law.real {ω | fieldOf (X.N ω) (X.B ω) ∈ C} :=
    measureReal_congr (eventuallyEqSet_iff.mpr hv)
  have e3 : X.law.real {ω | s < X.score 0 p u 0 ω ∧ t < X.score 0 p v 0 ω} =
      X.law.real {ω | ∀ i : Bool, fieldOf (X.N ω) (X.B ω) ∈ (bif i then A else C)} := by
    refine measureReal_congr (eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hu, hv] with ω h1 h2
    simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false]
    exact (and_congr h1 h2).trans and_comm
  rw [e1, e2, e3]
  exact key

end TetrominoDeposition.Ages.Diagram
