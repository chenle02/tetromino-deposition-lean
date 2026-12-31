/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.BoxReader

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

lemma write_out (h : z ∉ J) (K : Bits) (a : List Bool) :
    writeMask J K a z = K z := by
  induction J generalizing K a with
  | nil => rfl
  | cons j J ih =>
    rw [List.mem_cons,not_or] at h
    obtain ⟨hz,hn⟩ := h
    cases a with
    | nil => rfl
    | cons b a => rw [writeMask,ih hn,update_of_ne hz]

lemma write_in (hd : J.Nodup) (K : Bits) (a : List Bool) (ha : a.length = J.length) :
    J.map (writeMask J K a) = a := by
  induction J generalizing K a with
  | nil => exact (List.length_eq_zero_iff.mp ha).symm
  | cons j J ih =>
    obtain ⟨hj,hd'⟩ := List.nodup_cons.mp hd
    cases a with
    | nil => simp at ha
    | cons b a =>
      rw [writeMask,List.map_cons,write_out hj,update_self,ih hd' _ _ (Nat.succ.inj ha)]

lemma read_after_write (hd : J.Nodup) (K L : Bits) (hz : z ∈ J) :
    writeMask J K (J.map L) z = L z :=
  List.map_inj_left.mp (write_in hd K _ (List.length_map (f:=L))) z hz

lemma write_prefix (A D : List Slot) (K L : Bits) :
    writeMask (A ++ D) K (A.map L) = writeMask A K (A.map L) := by
  induction A generalizing K with
  | nil => cases D <;> rfl
  | cons z A ih => simp only [List.cons_append,List.map_cons,writeMask,ih]

lemma rewrite_mask (hd : J.Nodup) (K : Bits) :
    writeMask J (exteriorMask J K) (J.map K) = K := by
  funext z
  by_cases hz : z ∈ J
  · exact read_after_write hd _ _ hz
  rw [write_out hz]
  simp [exteriorMask,hz]

end TetrominoDeposition.Cell
