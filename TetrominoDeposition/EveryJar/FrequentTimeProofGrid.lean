/-
Le Chen. T:line-variance (c), L:jar-time.
A backward test on a deterministic mesh. Each step reads the new interval
and a test on the earlier record. Only intervals without a decision are charged.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeProofPaths
public import TetrominoDeposition.Graphical.Refinement
public import TetrominoDeposition.Cell.RestartInputs

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.EveryJar.FrequentGrid

open Graphical Cell

/-- The flag describes the decision immediately to the right. It starts
false, so the terminal wait is free. -/
def charge (f : Bool) (x : ℝ) : ℝ := if f then x else 0

def choices : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) 3) ×ˢ (Finset.Icc (-1 : ℤ) 4)

lemma choices_card : choices.card = 24 := by decide

def idle (d : Time) (i : ℤ) : Set Catalogue := {z | z.1 i d = 0}

def hit (d : Time) (i : ℤ) : Set Catalogue := {z | z.1 i d ≠ 0}

def rare (μ : Measure Mark) (d : Time) (i : ℤ) : Set Catalogue :=
  hit d i ∩ {z | μ.real {z.2 (i,0)} < 1 / 8192}

def combine (s : Time) (A D : Set Catalogue) : Set Catalogue :=
  A ∩ resumeAt s ⁻¹' D

/-- In a decision interval we allow all four anchors and six offsets, even
without checking coverage. A frequent step can use any hit. A rare step
must see a rare first mark at its anchor. Neither spends any budget here. -/
def grid (μ : Measure Mark) (d : Time) : ℕ → ℤ → Bool → ℝ → Set Catalogue
  | 0, _, _, a => {_z | 0 ≤ a}
  | k+1, y, f, a =>
    let s := tick 0 d k
    combine s (grid μ d k y f (a - charge f d)) (idle d y) ∪
      ⋃ jc ∈ choices,
        (combine s (grid μ d k (y-jc.1+jc.2) true a) (hit d (y-jc.1)) ∪
         combine s (grid μ d k (y-jc.1+jc.2) false a) (rare μ d (y-jc.1)))

lemma idle_meas (d : Time) (i : ℤ) : MeasurableSet (idle d i) :=
  measurable_fst.eval.eval (measurableSet_singleton _)

lemma hit_meas (d : Time) (i : ℤ) : MeasurableSet (hit d i) :=
  (idle_meas d i).compl

lemma rare_meas (μ : Measure Mark) (d : Time) (i : ℤ) : MeasurableSet (rare μ d i) := by
  have hm : MeasurableSet {g : Mark | μ.real {g} < 1 / 8192} :=
    (to_countable _).measurableSet
  have hb : Measurable (fun z : Catalogue => z.2 (i,0)) := measurable_snd.eval
  exact (hit_meas d i).inter (hb hm)

lemma combine_meas (s : Time) {A D : Set Catalogue} (ha : MeasurableSet A)
    (hd : MeasurableSet D) : MeasurableSet (combine s A D) :=
  ha.inter (resume_meas s hd)

lemma grid_meas (μ : Measure Mark) (d : Time) (k : ℕ) (y : ℤ) (f : Bool) (a : ℝ) :
    MeasurableSet (grid μ d k y f a) := by
  induction k generalizing y f a with
  | zero => rw [grid]; exact test_const _
  | succ k ih =>
    rw [grid]
    refine (combine_meas _ (ih _ _ _) (idle_meas _ _)).union ?_
    refine MeasurableSet.biUnion choices.countable_toSet fun jc _ => ?_
    exact (combine_meas _ (ih _ _ _) (hit_meas _ _)).union
      (combine_meas _ (ih _ _ _) (rare_meas _ _ _))

variable {n : Counts} {s d T : Time}

private lemma resume_count (hs : s + d ≤ T) (n : Counts) (b : Marks) (i : ℤ) :
    (resumeAt s (atCut T (n,b))).1 i d = (resumeAt s (n,b)).1 i d := by
  simp only [resumeAt, atCut, stopped, min_eq_left hs, min_eq_left (le_self_add.trans hs)]

private lemma resume_rare (hn : regular n) (hs : s + d ≤ T)
    (μ : Measure Mark) (b : Marks) (i : ℤ) :
    resumeAt s (atCut T (n,b)) ∈ rare μ d i ↔ resumeAt s (n,b) ∈ rare μ d i := by
  simp only [rare, hit, mem_inter_iff, mem_ofPred_eq, resume_count hs]
  refine and_congr_right fun h => ?_
  have hi : n i s < n i T :=
    (Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero h)).trans_le ((hn i).2.1 hs)
  simp [resumeAt, atCut, stopped, min_eq_left (le_self_add.trans hs), hi]

/-- Stopping at or beyond the last tick preserves all tests. The mark of
an empty interval may be padded, but the rare test requires a hit. -/
lemma grid_cut (hn : regular n) (b : Marks) (μ : Measure Mark) (d : Time)
    (k : ℕ) (y : ℤ) (f : Bool) (a : ℝ) (hT : tick 0 d k ≤ T) :
    atCut T (n,b) ∈ grid μ d k y f a ↔ (n,b) ∈ grid μ d k y f a := by
  induction k generalizing y f a with
  | zero => simp only [grid, mem_ofPred_eq]
  | succ k ih =>
    rw [tick_succ] at hT
    have h := le_self_add.trans hT
    simp only [grid, combine, mem_union, mem_iUnion, mem_inter_iff, mem_preimage,
      ih _ _ _ h, resume_rare hn hT, idle, hit, mem_ofPred_eq, resume_count hT]

end TetrominoDeposition.EveryJar.FrequentGrid
