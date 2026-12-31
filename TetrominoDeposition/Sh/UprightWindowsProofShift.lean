/-
Le Chen. T:sh-order, I12e. Finite support, change of sites and common vertical offset.
Adapted from Exchange.WindowsCapped. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofCore
public import TetrominoDeposition.Exchange.WindowsCapped

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Bar (launchArr launchLab edgeMarks)
open Exchange.PriceSample (shiftArr)
open Exchange.Windows (add_lt_iff)

variable {s : System} {l z : ℤ}

lemma arrival_finite (hs : Admissible s) (J : Bool) : {i | arr s J i ≠ ⊥}.Finite := by
  have hf (y : ℤ) := Cell.starts_finite (b := edgeMarks) (y := y) hs.good (clock_times hs).2.1
  have hk : Function.Injective (fun i : ℤ => i+s.cut.2) := add_left_injective _
  cases J with
  | false =>
    refine ((hf s.list.j).preimage hk.injOn).subset ?_
    intro i hi he
    refine hi ?_
    change Cell.passage s.counts edgeMarks s.rest.toNNReal s.hor.toNNReal (i+s.cut.2)
      s.list.j = ⊥ at he
    simp only [arr,choose,Bool.false_eq_true,ite_false,Bar.pval,he]
    rfl
  | true =>
    have hh := finite_iUnion fun k : Fin s.list.size => hf (s.list.site k)
    refine (hh.preimage hk.injOn).subset ?_
    intro i hi
    by_contra hc
    refine hi ?_
    simp only [arr,choose,ite_true]
    refine (Finset.sup_eq_bot_iff _ _).mpr fun k _ => ?_
    have he : Cell.passage s.counts edgeMarks s.rest.toNNReal s.hor.toNNReal
        (i+s.cut.2) (s.list.site k) = ⊥ := by
      by_contra hh
      exact hc (mem_iUnion.mpr ⟨k,hh⟩)
    unfold Bar.pval
    rw [he]
    rfl

lemma level_finite (hs : Admissible s) (β : ℝ) (J : Bool) : {i | level s β J i ≠ ⊥}.Finite :=
  (arrival_finite hs J).subset fun _ hi he => hi (by unfold level; rw [he]; rfl)

/-- The launch and the displacement commute with a translation of the sites. -/
lemma updated_shift {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (y : ℤ) :
    shiftArr (launchArr 1 (3/4) (l+z) F) (launchLab (3/4) (l+z) F lab) (y+z) =
      shiftArr (launchArr 1 (3/4) l fun i => F (i+z))
        (launchLab (3/4) l (fun i => F (i+z)) fun i => lab (i+z)) y := by
  have e1 (y : ℤ) : launchArr 1 (3/4) (l+z) F (y+z) = launchArr 1 (3/4) l (fun i => F (i+z)) y := by
    unfold launchArr
    have c1 : (y+z = l+z) ↔ y = l := by omega
    have c2 : (y+z = l+z-1 ∨ y+z = l+z+1) ↔ (y = l-1 ∨ y = l+1) := by omega
    simp only [c1,c2]
  have e2 (y : ℤ) : launchLab (3/4) (l+z) F lab (y+z) =
      launchLab (3/4) l (fun i => F (i+z)) (fun i => lab (i+z)) y := by
    unfold launchLab
    have c2 : (y+z = l+z-1 ∨ y+z = l+z+1) ↔ (y = l-1 ∨ y = l+1) := by omega
    simp only [c2]
  unfold shiftArr
  rw [show y+z+1 = y+1+z by ring]
  simp only [e1,e2]

/-- The launch and the displacement commute with a common constant. -/
lemma updated_const {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} (c : ℝ) (y : ℤ) :
    shiftArr (launchArr 1 (3/4) l fun i => F i + (c:WithBot ℝ))
      (launchLab (3/4) l (fun i => F i + (c:WithBot ℝ)) lab) y =
      shiftArr (launchArr 1 (3/4) l F) (launchLab (3/4) l F lab) y + (c:WithBot ℝ) := by
  have e1 (y : ℤ) : launchArr 1 (3/4) l (fun i => F i + (c:WithBot ℝ)) y =
      launchArr 1 (3/4) l F y + (c:WithBot ℝ) := by
    unfold launchArr
    split_ifs
    · rw [add_right_comm]
    · rw [add_right_comm (F l),max_add_add_right]
    · rfl
  have e2 : launchLab (3/4) l (fun i => F i + (c:WithBot ℝ)) lab = launchLab (3/4) l F lab := by
    funext y
    unfold launchLab
    rw [add_right_comm (F l) (c:WithBot ℝ)]
    simp only [add_lt_iff]
  unfold shiftArr
  rw [e2,← max_add_add_right]
  congr 1
  · split_ifs
    · rfl
    · exact e1 y
  · split_ifs
    · exact e1 (y+1)
    · rfl

end TetrominoDeposition.Sh.Upright.Windows
