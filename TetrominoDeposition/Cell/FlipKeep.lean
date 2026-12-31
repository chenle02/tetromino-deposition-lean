/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.MaskReader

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

def flipKeep (z : Slot) (x : TrialField) : TrialField :=
  fun j => if j = z then (!(x j).1,(x j).2) else x j

lemma flipKeep_law (δ : unitInterval) (z : Slot) :
    MeasurePreserving (flipKeep z) (fieldLaw δ) (fieldLaw δ) := by
  let μ := bernoulliMeasure true false unitInterval.half
  let ν := bernoulliMeasure true false δ
  have hn : MeasurePreserving Bool.not μ μ :=
    ⟨measurable_of_countable _,(fair_not (β:=unitInterval.half) rfl).map_eq⟩
  let a (j : Slot) (b : Trial) := if j = z then (!b.1,b.2) else b
  have ma (j) : Measurable (a j) := measurable_of_countable _
  have ha (j) : (trialLaw δ).map (a j) = trialLaw δ := by
    by_cases hj : j = z
    · simp only [a,hj,↓reduceIte]
      exact (hn.prod (MeasurePreserving.id ν)).map_eq
    · simp only [a,hj,↓reduceIte]
      exact Measure.map_id
  refine ⟨Measurable.of_eval fun j => (ma j).comp (measurable_pi_apply j),?_⟩
  change (fieldLaw δ).map (fun x j => a j (x j)) = _
  rw [fieldLaw,Measure.infinitePi_map_pi _ ma]
  exact congrArg Measure.infinitePi (funext ha)

lemma chronology.flip_before (h : chronology Λ r T n J) (hn : good n) (hz : z ∈ J)
    (x : TrialField) :
    earlierMask n (stamp (candidates n) T z) (keepMask (flipKeep z x)) (keepMask x) := by
  intro i v hv hr
  have ha : slotAt (candidates n) i v ≠ z := by
    intro he
    have ht : stamp (candidates n) T (slotAt (candidates n) i v) = v :=
      (arrival_of_ring (candidates_good hn).1 hr
        (hv.le.trans (h.time hn hz).1.2)).2
    rw [he] at ht
    exact hv.ne ht.symm
  simp [keepMask,flipKeep,ha]

lemma chronology.flip_test (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (hz : z ∈ J) (u : ℝ) (x : TrialField) :
    slotEligible u r T p (keepMask (flipKeep z x)) z =
      slotEligible u r T p (keepMask x) z :=
  pretest_mask hp (h.flip_before hp hz x) (h.time hp hz).2.1.1 u r z.1

end TetrominoDeposition.Cell
