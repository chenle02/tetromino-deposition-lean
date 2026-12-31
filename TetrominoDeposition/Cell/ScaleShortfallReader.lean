/-
Le Chen. The penalized event on a translated interval decreases under insertion. Book, Chapter
15 (E:fixed-shortfall).
-/
module

public import TetrominoDeposition.Ages.InsertRoute
public import TetrominoDeposition.Cell.AssociationTarget
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace ScaleShortfall

open Ages.Diagram Ages.Diagram.Confined Ages.Insert

/-- All words ending in the block about z satisfy the same displacement bound. -/
def block (t : Time) (v b δ η : ℝ) (z : ℤ) : Set ClockField :=
  {F | ∀ x y q : ℤ, |(y : ℝ) - z| ≤ b ^ 2 → q ∈ wordWeights t F x y →
    (q : ℝ) - (t : ℝ) * v + η * |(x : ℝ) - y| / b ≤ -δ * b}

lemma block_meas (t : Time) (v b δ η : ℝ) (z : ℤ) :
    MeasurableSet (block t v b δ η z) :=
  test_forall fun x => test_forall fun y => test_forall fun q =>
    test_imp (test_const _) (test_imp (wordWeights_meas t x y q) (test_const _))

/-- This applies both to the original field and to the field after insertion. -/
lemma tracked {n : Counts} {m : Bits} {F : ClockField} {t : Time}
    (hn : regular n) (hf : ∀ W, Tracks F n m 0 t 0 W) (x y : ℤ) :
    wordWeights t F x y = weightsAt n (marks m) 0 t x y := by
  ext q
  change (∃ cs, word F t cs y (Ioc 0 t) x q) ↔ ∃ cs, Route n (marks m) 0 y (Ioc 0 t) cs x q
  apply exists_congr
  intro cs
  simpa only [add_zero, zero_add] using
    (word_iff (x := x) (k := q) hn (hf _) (confined_sum cs y) Subset.rfl (moved_closed 0 0 t))

lemma read_field {n : Counts} (hn : regular n) (m : Bits) (t : Time) (x y : ℤ) :
    wordWeights t (fieldOf n m) x y = weightsAt n (marks m) 0 t x y :=
  tracked hn (tracks_field hn m t) x y

lemma block_down {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hm : MarkedClocks α P N M) (t : Time) (v b δ η : ℝ) (z : ℤ) :
    MonotoneByInsertion P α (fun ω => fieldOf (N ω) (M ω)) false (block t v b δ η z) := by
  intro pt _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : (0 : ℝ) < r)
  have hu : (0 : Time) < r.toNNReal := Real.toNNReal_pos.mpr hr
  filter_upwards [regular_ae hm.1, ae_all_iff.mpr fun i => quiet_at hm.1 i r.toNNReal] with ω hn hq
  intro h x y q hy hw
  rw [read_field hn] at hw
  obtain ⟨cs, hp⟩ := hw
  obtain ⟨cs', q', hle, hp'⟩ := lift_window (z := pt.1) hn hu hq pt.2 (M ω) hp
  have hw' : q' ∈ wordWeights t (insertAt pt r.toNNReal (fieldOf (N ω) (M ω))) x y := by
    rw [tracked (regular_add (z := pt.1) hn hu hq) (tracks_add hn hu hq pt.2 (M ω) t)]
    exact ⟨cs', hp'⟩
  have hle' : (q : ℝ) ≤ q' := by exact_mod_cast hle
  linarith [h x y q' hy hw']

end ScaleShortfall

end TetrominoDeposition.Cell
