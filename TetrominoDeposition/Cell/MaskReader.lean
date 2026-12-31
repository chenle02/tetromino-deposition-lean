/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.ClockApplicationTarget
public import TetrominoDeposition.Cell.ChronologyClosure
public import TetrominoDeposition.Cell.RetentionClosure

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

lemma keep_meas : Measurable keepMask :=
  Measurable.of_eval fun z => (measurable_pi_apply z).fst

lemma masked_meas (e : Bool) :
    Measurable fun a : ParentHistory × Bits => maskedHistory a.1 a.2 e :=
  (((stream_measurable e).comp
    ((candidates_meas.comp measurable_fst.fst.fst).prodMk measurable_snd)).prodMk
      ((compress_meas e).comp (measurable_snd.prodMk measurable_fst.fst.snd))).prodMk
    ((compress_meas e).comp (measurable_snd.prodMk measurable_fst.snd))

lemma outside_meas (J : List Slot) : Measurable (exteriorMask J) := by
  refine Measurable.of_eval fun z => ?_
  by_cases hz : z ∈ J
  · simp only [exteriorMask,hz,↓reduceIte]; exact measurable_const
  · simp only [exteriorMask,hz,↓reduceIte]; exact measurable_pi_apply z

lemma write_meas (J : List Slot) (l : List Bool) :
    Measurable fun K => writeMask J K l := by
  induction J generalizing l with
  | nil => exact measurable_id
  | cons z J ih =>
    cases l with
    | nil => exact measurable_id
    | cons a l =>
      apply (ih l).comp (f:=fun K : Bits => update K z a)
      refine Measurable.of_eval fun j => ?_
      by_cases hj : j = z
      · subst j; simp only [update_self]; exact measurable_const
      · simp only [update_of_ne hj]; exact measurable_pi_apply j

def readEligible (u : ℝ) (r T : Time) (p : ParentHistory) (K : Bits) (z : Slot) :=
  let t := stamp (candidates p.1.1) T z
  readTest u r T (((maskedHistory p K true,t),z.1),p.1.2 z,p.2 z)

lemma readEligible_meas (u : ℝ) (r T : Time) (z : Slot) :
    Measurable fun a : ParentHistory × Bits => readEligible u r T a.1 a.2 z :=
  (readTest_meas u r T).comp ((((masked_meas true).prodMk
    (stamp_measurable (candidates_meas.comp measurable_fst.fst.fst) T z)).prodMk
    measurable_const).prodMk (measurable_fst.fst.snd.eval.prodMk measurable_fst.snd.eval))

lemma chronology.read_eligible (h : chronology Λ r T p.1.1 J)
    (hp : good p.1.1) (hz : z ∈ J) (u : ℝ) (K : Bits) :
    readEligible u r T p K z = slotEligible u r T p K z := by
  obtain ⟨ht,_,he⟩ := h.time hp hz
  simp only [readEligible,readTest_eq (masked_good (p:=p) hp K true) ht.2,
    slotEligible,testCandidate,he]

end TetrominoDeposition.Cell
