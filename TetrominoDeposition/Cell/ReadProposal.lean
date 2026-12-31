/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ReadOpenOrigin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {p q : ParentHistory} {K L : Bits} {r s t T v : Time} {i j : ℤ}
  {a b : Bool} {u : ℝ} {w : Set Time} {l : List ℤ}

def readAtOffset (T : Time) (u : ℝ) (c : ℤ) (x : LaunchSite) : ℝ :=
  readPrior 0 T x.1.1.1.1 x.1.1.1.2 (initialLine u) x.1.2 (x.2+c)

lemma offset_meas (T : Time) (u : ℝ) (c : ℤ) : Measurable (readAtOffset T u c) := by
  apply measurable_from_prod_countable_left
  intro i
  exact readPrior_meas measurable_fst.fst.fst measurable_fst.fst.snd measurable_const
    measurable_snd 0 T (i+c)

def readMove (u : ℝ) (T : Time) (x : LaunchQuery) :=
  bestMove x.2.1 true x.2.2 (fun c => readAtOffset T u c x.1)

lemma readMove_meas (u : ℝ) (T : Time) : Measurable (readMove u T) :=
  move_meas measurable_snd.fst measurable_snd.snd
    (Measurable.of_eval fun c => (offset_meas T u c).comp measurable_fst) true

lemma readMove_eq (hp : good p.1.1) (ht : t ≤ T) (u : ℝ) (i : ℤ) (a b : Bool) :
    readMove u T (((p,t),i),a,b) = proposedOffset u t p i a b := by
  simp only [readMove,readAtOffset,proposedOffset,readPrior_eq hp ht]

def readTest (u : ℝ) (r T : Time) (x : LaunchQuery) : Bool :=
  decide (readOpenOrigin u r T (x.1.1,x.1.2 + readMove u T x) = 0)

lemma readTest_meas (u : ℝ) (r T : Time) : Measurable (readTest u r T) := by
  have hd := measurable_of_countable (fun j : ℤ => decide (j = 0))
  exact hd.comp ((readOpen_meas u r T).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add (readMove_meas u T))))

lemma readTest_eq (hp : good p.1.1) (ht : t ≤ T) (u : ℝ) (r : Time) (i : ℤ) (a b : Bool) :
    readTest u r T (((p,t),i),a,b) = eligible u r t p i a b := by
  simp only [readTest,eligible,readMove_eq hp ht,readOpen_eq hp ht]

end TetrominoDeposition.Cell
