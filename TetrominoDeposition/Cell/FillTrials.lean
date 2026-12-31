/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.SlotWrite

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

lemma fill_out (h : z ∉ J) (x : TrialField) (a : List Trial) :
    fill J x a z = x z := by
  induction J generalizing x a with
  | nil => rfl
  | cons j J ih =>
    rw [List.mem_cons,not_or] at h
    obtain ⟨hz,hn⟩ := h
    cases a with
    | nil => rfl
    | cons b a => rw [fill,ih hn,update_of_ne hz]

lemma fill_in (hd : J.Nodup) (x : TrialField) (a : List Trial) (ha : a.length = J.length) :
    J.map (fill J x a) = a := by
  induction J generalizing x a with
  | nil => exact (List.length_eq_zero_iff.mp ha).symm
  | cons j J ih =>
    obtain ⟨hj,hd'⟩ := List.nodup_cons.mp hd
    cases a with
    | nil => simp at ha
    | cons b a =>
      rw [fill,List.map_cons,fill_out hj,update_self,ih hd' _ _ (Nat.succ.inj ha)]

lemma fill_exterior (J : List Slot) (x : TrialField) (a : List Trial) :
    exteriorMask J (keepMask (fill J x a)) = exteriorMask J (keepMask x) := by
  funext z
  by_cases hz : z ∈ J
  · simp [exteriorMask,hz]
  simp [exteriorMask,keepMask,hz,fill_out hz]

lemma outside_changed (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (x : TrialField) (hz : z ∉ J) :
    changedMask δ u r T p J x z = keepMask x z := by
  rw [changedMask,write_out hz]
  simp [exteriorMask,hz]

end TetrominoDeposition.Cell
