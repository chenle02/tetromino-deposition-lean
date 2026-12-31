/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.ReadDecision

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

abbrev InputTrial := ParentHistory × TrialField

def readChanged (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : InputTrial) : Bits :=
  writeMask J (exteriorMask J (keepMask a.2)) (readDecision δ u r T J a).past.reverse

def readStop (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot)
    (a : InputTrial) : ℝ :=
  if 2 ≤ (readDecision δ u r T J a).density then 1 else 0

lemma readChanged_meas (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readChanged δ u r T J) :=
  measurable_run (E:=readRule u r T J) (readRule_meas u r T J)
    (Y:=Prod.snd) measurable_snd δ J initial
    (fun b a => writeMask J (exteriorMask J (keepMask a.2)) b.past.reverse)
    (fun _ => (write_meas J _).comp ((outside_meas J).comp (keep_meas.comp measurable_snd)))

lemma readStop_meas (δ : unitInterval) (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readStop δ u r T J) :=
  measurable_run (E:=readRule u r T J) (readRule_meas u r T J)
    (Y:=Prod.snd) measurable_snd δ J initial
    (fun b _ => if 2 ≤ b.density then (1:ℝ) else 0) (fun _ => measurable_const)

def readCost (u : ℝ) (r T : Time) (J : List Slot) (a : InputTrial) : ℝ :=
  ((J.filter (readEligible u r T a.1 (keepMask a.2))).length : ℝ)

lemma readCost_eq (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (u : ℝ) (x : TrialField) :
    readCost u r T J (p,x) = ordinaryCost u r T p J x := by
  have he := List.filter_congr (p:=readEligible u r T p (keepMask x))
    (q:=slotEligible u r T p (keepMask x)) (l:=J) (fun z hz => h.read_eligible hp hz u _)
  exact congrArg (fun l : List Slot => (l.length : ℝ)) he

lemma readCost_meas (u : ℝ) (r T : Time) (J : List Slot) :
    Measurable (readCost u r T J) := by
  induction J with
  | nil => unfold readCost; simp
  | cons z J ih =>
    have hm : Measurable fun a : InputTrial => readEligible u r T a.1 (keepMask a.2) z :=
      test_pair_meas (F:=fun p k => readEligible u r T p k z)
        (readEligible_meas u r T z) measurable_fst (keep_meas.comp measurable_snd)
    have he : readCost u r T (z::J) = fun a : InputTrial =>
        if readEligible u r T a.1 (keepMask a.2) z then readCost u r T J a + 1
        else readCost u r T J a := by
      funext a
      simp only [readCost,List.filter_cons]
      split <;> simp
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      (ih.add measurable_const) ih

end TetrominoDeposition.Cell
