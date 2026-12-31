module

public import TetrominoDeposition.Ring.Ranks
public import TetrominoDeposition.Ring.Insert

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {n : Counts} {i : ZMod L} {u : Time}

/-- Keep exactly the observations strictly before u. All later values
are padding. The truncated field need not itself be a clock process. -/
def past (c : SiteCounts L) (u : Time) : SiteCounts L :=
  fun b t => if t < u then c b t else 0

lemma past_meas (L : ℕ) : Measurable (fun p : SiteCounts L × Time => past p.1 p.2) := by
  refine Measurable.of_eval fun b => Measurable.of_eval fun t => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    measurable_fst.eval.eval measurable_const

lemma past_state (hn : regular n) {k : ℕ} (hk : k < total (sites L n) u) (b : ZMod L) :
    stateAt (past (sites L n) u) k b = stateAt (sites L n) k b := by
  unfold stateAt
  refine iSup_congr fun m => ?_
  by_cases h : CountingPath.d m < u
  · simp [total,past,h]
    rfl
  · have e := hk.trans_le (total_mono L hn (le_of_not_gt h))
    rw [ite_eq_right (not_le.mpr e)]
    simp [past,h]

lemma past_anchor (hn : regular n) (hf : ring n i.val u) {k : ℕ}
    (hk : k < prior (sites L n) u) :
    anchor (past (sites L n) u) k = anchor (sites L n) k := by
  have h : k+1 < total (sites L n) u := by rw [total_jump (i:=i) hn hf]; omega
  unfold anchor
  simp only [past_state hn h, past_state hn ((Nat.lt_succ_self k).trans h)]

omit [NeZero L] in
lemma past_plant (i : ZMod L) (u : Time) (c : SiteCounts L) :
    past (plant i u c) u = past c u := by
  funext b t
  by_cases h : t < u
  · simp [past,plant,h,h.not_ge]
  · simp [past,h]

lemma prior_plant (i : ZMod L) (u : Time) (c : SiteCounts L) :
    prior (plant i u c) u = prior c u := by
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold Cell.openCount
  refine iSup_congr fun m => ?_
  by_cases h : CountingPath.d m < u
  · simp [plant,h,h.not_ge]
  · simp [h]

lemma total_plant (i : ZMod L) (u : Time) (c : SiteCounts L) :
    total (plant i u c) = fun t => total c t + if u ≤ t then 1 else 0 := by
  funext t
  by_cases h : u ≤ t <;> simp [total,plant,h,Finset.sum_add_distrib]

end TetrominoDeposition.Ring
