/-
Le Chen. Reading a single path from the two clock streams at each visited site. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedDef
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

def arrive (F : ClockField) (T : Time) (y : ℤ) (p : Bool × ℕ) : Time :=
  arrival (fun i => F (i,p.1)) y T p.2

def active (F : ClockField) (T : Time) (y : ℤ) (w : Set Time) (p : Bool × ℕ) :=
  p.2 < F (y,p.1) T ∧ arrive F T y p ∈ w

/-- Both colours enter the latest-launch test, also for a stay. -/
def word (F : ClockField) (T : Time) : List ℤ → ℤ → Set Time → ℤ → ℤ → Prop
  | [], y, w, x, k => y = x ∧ k = 0 ∧ ∀ p, ¬active F T y w p
  | c :: cs, y, w, x, k => ∃ p : Bool × ℕ, active F T y w p ∧
      (∀ r, active F T y w r → arrive F T y r ≤ arrive F T y p) ∧ c ∈ readers (cell p.1) ∧
      ∃ l : ℤ, k = weight (cell p.1) 0 c + l ∧
        word F T cs (y+c) (Ioo 0 (arrive F T y p)) x l

lemma arrive_meas (T : Time) (y : ℤ) (p : Bool × ℕ) :
    Measurable (fun F => arrive F T y p) :=
  (measurable_arrival y T p.2).comp (show Measurable (fun (F : ClockField) i => F (i,p.1)) from
    Measurable.of_eval fun _ => measurable_pi_apply _)

lemma both {p q : ClockField → Prop} (hp : MeasurableSet {F | p F})
    (hq : MeasurableSet {F | q F}) : MeasurableSet {F | p F ∧ q F} := hp.inter hq

lemma word_meas (T : Time) (cs : List ℤ) (x y k : ℤ) (w : ClockField → Set Time)
    (hw : ∀ i p, MeasurableSet {F | arrive F T i p ∈ w F}) :
    MeasurableSet {F | word F T cs y (w F) x k} := by
  induction cs generalizing y k w with
  | nil =>
    simp only [word]
    refine both (test_const _) (both (test_const _) (test_forall fun p => ?_))
    have hm : MeasurableSet {F | active F T y (w F) p} := by
      unfold active
      exact both (measurableSet_lt measurable_const ((measurable_pi_apply _).eval)) (hw y p)
    exact hm.compl
  | cons c cs ih =>
    have hm (p : Bool × ℕ) : MeasurableSet {F | active F T y (w F) p} := by
      unfold active
      exact both (measurableSet_lt measurable_const ((measurable_pi_apply _).eval)) (hw y p)
    simp only [word]
    refine test_exists fun p => both (hm p) (both ?_
      (both (test_const _) (test_exists fun l => both (test_const _) ?_)))
    · exact test_forall fun r => test_imp (hm r)
        (measurableSet_le (arrive_meas T y r) (arrive_meas T y p))
    · refine ih (y+c) l (fun F => Ioo 0 (arrive F T y p)) fun i r => ?_
      exact (measurableSet_lt measurable_const (arrive_meas T i r)).inter
        (measurableSet_lt (arrive_meas T i r) (arrive_meas T y p))

end Confined

end TetrominoDeposition.Ages.Diagram
