/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.EarlierSlots
public import TetrominoDeposition.Cell.TrialPath

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma respects_len {a : Prop} {L : List Rule} {past out : List Bool}
    {l : List Trial} (h : respects a L past l out) : out.length = L.length := by
  induction L generalizing past l out with
  | nil => cases out <;> cases l <;> simp_all [respects]
  | cons e L ih =>
    cases out with
    | nil => cases l <;> simp [respects] at h
    | cons b bs =>
      cases l with
      | nil => simp [respects] at h
      | cons c cs =>
        exact congrArg Nat.succ (ih h.2.2)

lemma decision_respects (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) :
    let y := decision δ u r T p J x
    let K := exteriorMask J (keepMask x)
    respects (y.density < 2) (J.map (slotRule u r T p J K)) [] (J.map x) y.past.reverse := by
  intro y K
  exact (trial_path δ.2.1 δ.2.2 (L:=J.map (slotRule u r T p J K)) (l:=J.map x)
    (by simp)).2.2.2.2.2

lemma read_changes (hd : J.Nodup) (δ : unitInterval) (u : ℝ) (r T : Time)
    (p : ParentHistory) (x : TrialField) :
    J.map (changedMask δ u r T p J x) = (decision δ u r T p J x).past.reverse := by
  apply write_in hd
  simpa only [List.length_map] using respects_len (decision_respects δ u r T p J x)

lemma exterior_changes (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (x : TrialField) (hz : z ∉ J) :
    changedMask δ u r T p J x z = exteriorMask J (keepMask x) z := by
  rw [outside_changed _ _ _ _ _ _ hz]
  simp [exteriorMask,hz]

end TetrominoDeposition.Cell
