/-
Le Chen. A countable test for a prescribed sequence of ring launches. Book L:rc-early, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Target
public import TetrominoDeposition.Ring.ShiftLow.Requests
public import TetrominoDeposition.Ring.ConditionalReturn.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Lift Shortfall Returns

variable {L : ℕ}

/-- Request one launch of the given site and colour per bin, latest first.
Repeated visits to a residue use the very same two streams. -/
def orders (X : Cell.ClockField) (s : Time) : List (Letter L) → Time → Prop
  | [], _ => True
  | a :: w, t =>
    ∃ (e : Bool) (r : ℚ), a.2 = Cell.cell e ∧ s ≤ stamp r ∧ stamp r < t ∧
      X (a.1.val,e) (stamp r) < X (a.1.val,e) t ∧ orders X s w (stamp r)

lemma orders_meas (s : Time) (w : List (Letter L)) (t : Time) :
    MeasurableSet {X | orders X s w t} := by
  induction w generalizing t with
  | nil =>
    simp only [orders]
    exact test_const _
  | cons a w ih =>
    simp only [orders]
    refine test_exists fun e => test_exists fun r => ?_
    simp only [ofPred_and]
    refine (test_const _).inter
      ((test_const _).inter ((test_const _).inter (MeasurableSet.inter ?_ (ih _))))
    exact measurableSet_lt (measurable_pi_apply ((a.1.val:ℤ),e)).eval
      (measurable_pi_apply ((a.1.val:ℤ),e)).eval

lemma orders_insert (p : Cell.Tag) (u : Time) {X : Cell.ClockField} {s t : Time}
    {w : List (Letter L)} (h : orders X s w t) :
    orders (Cell.insertAt p u X) s w t := by
  induction w generalizing t with
  | nil => simp [orders]
  | cons a w ih =>
    rw [orders] at h ⊢
    obtain ⟨e,r,he,hs,ht,hg,tail⟩ := h
    refine ⟨e,r,he,hs,ht,?_,ih tail⟩
    unfold Cell.insertAt
    split
    · next hp =>
      rw [ite_eq_left (And.intro hp.1 (hp.2.trans ht.le))]
      exact Nat.add_lt_add_right hg _
    · exact (Nat.add_zero _).trans_lt (hg.trans_le (Nat.le_add_right _ _))

def above (s t : Time) (x : ZMod L) (h : ℝ) : Set Cell.ClockField :=
  {X | ∃ w : List (Letter L), h < run w.reverse 0 x ∧ orders X s w t}

lemma above_meas [NeZero L] (s t : Time) (x : ZMod L) (h : ℝ) : MeasurableSet (above s t x h) :=
  test_exists fun w => (test_const _).inter (orders_meas s w t)

lemma above_increasing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α : unitInterval) (X : Ω → Cell.ClockField) (s t : Time) (x : ZMod L) (h : ℝ) :
    Cell.MonotoneByInsertion P α X true (above s t x h) := by
  intro p _
  refine Eventually.of_forall fun u => Eventually.of_forall fun ω => ?_
  change X ω ∈ above s t x h → Cell.insertAt p u.toNNReal (X ω) ∈ above s t x h
  rintro ⟨w,hw,ho⟩
  exact ⟨w,hw,orders_insert _ _ ho⟩

end TetrominoDeposition.Ring.Early
