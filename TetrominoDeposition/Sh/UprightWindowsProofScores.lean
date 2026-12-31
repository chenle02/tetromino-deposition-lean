/-
Le Chen. T:sh-order, I12e. The left list, singleton and free continuation at the relative
site. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofPlace
public import TetrominoDeposition.Sh.UprightFamilyProofScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open FamilyProof (four four_quarter four_coe)
open Bar (sMax hMax edgeMarks pval)
open Graphical (Time good)

variable {s : System} {J : Bool} {i j : ℤ} {c : ℝ} {v : ℤ → WithBot ℝ}

def choose (s : System) (J : Bool) (v : ℤ → WithBot ℝ) : WithBot ℝ :=
  if J then Finset.univ.sup fun k : Fin s.list.size =>
    (s.list.offer k:WithBot ℝ) + v (s.list.site k)
  else v s.list.j

def arr (s : System) (J : Bool) (i : ℤ) :=
  choose s J fun y => quarter (pval s.counts edgeMarks s.rest.toNNReal s.hor.toNNReal
    (i+s.cut.2) y)

def mx (s : System) (J : Bool) :=
  choose s J fun y => quarter (sMax s.counts edgeMarks s.hor.toNNReal y)

def cont (s : System) (i : ℤ) := ((data s).cont (i+s.cut.2)).unbotD 0

lemma choose_le (ho : offer s J i c) :
    (c:WithBot ℝ) + v (i+s.cut.2) ≤ choose s J v := by
  cases J with
  | true =>
    obtain ⟨k,hk,rfl⟩ := ho
    rw [← hk]
    exact Finset.le_sup (f := fun l : Fin s.list.size =>
      (s.list.offer l:WithBot ℝ) + v (s.list.site l)) (Finset.mem_univ k)
  | false =>
    obtain ⟨hj,rfl⟩ := ho
    simp [choose,hj]

lemma choose_eq (s : System) (J : Bool) (v : ℤ → WithBot ℝ) :
    ∃ i c, offer s J i c ∧ choose s J v = (c:WithBot ℝ) + v (i+s.cut.2) := by
  cases J with
  | true =>
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨(⟨0,s.list.nonempty⟩ : Fin s.list.size),Finset.mem_univ _⟩
      (fun l => (s.list.offer l:WithBot ℝ) + v (s.list.site l))
    exact ⟨s.list.site k - s.cut.2,_,⟨k,by ring,rfl⟩,by rw [sub_add_cancel]; exact hk⟩
  | false => exact ⟨s.list.j - s.cut.2,0,⟨by ring,rfl⟩,by simp [choose]⟩

lemma choose_attained (hb : choose s J v ≠ ⊥) :
    ∃ (i : ℤ) (c r : ℝ), offer s J i c ∧ v (i+s.cut.2) = (r:WithBot ℝ) ∧
      choose s J v = ((c+r:ℝ):WithBot ℝ) := by
  obtain ⟨i,c,ho,he⟩ := choose_eq s J v
  have hv : v (i+s.cut.2) ≠ ⊥ := fun h => hb (by rw [he,h,WithBot.add_bot])
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hv
  exact ⟨i,c,r,ho,hr.symm,by rw [he,← hr,WithBot.coe_add]⟩

lemma quarter_mono {a b : WithBot ℝ} (h : a ≤ b) : quarter a ≤ quarter b := by
  rw [← four.le_iff_le,four_quarter,four_quarter]
  exact h

lemma flat_ne {n : Graphical.Counts} (hn : good n) (t : Time) (y : ℤ) :
    quarter (sMax n edgeMarks t y) ≠ ⊥ := by
  rw [Bar.Winner.flat hn]
  exact WithBot.coe_ne_bot

lemma mx_eq (hs : Admissible s) (J : Bool) : mx s J = (best s J : WithBot ℝ) := by
  have hb : mx s J ≠ ⊥ := by
    obtain ⟨i,c,_,he⟩ := choose_eq s J
      (fun y => quarter (sMax s.counts edgeMarks s.hor.toNNReal y))
    unfold mx
    rw [he]
    rw [Ne,WithBot.add_eq_bot]
    exact not_or.mpr ⟨WithBot.coe_ne_bot,flat_ne hs.good _ _⟩
  have h : (mx s J).unbotD 0 = best s J := by cases J <;> rfl
  rw [← h]
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hb
  rw [← hr]
  rfl

lemma cont_eq (hs : Admissible s) (i : ℤ) :
    quarter (hMax s.counts edgeMarks s.rest.toNNReal (i+s.cut.2)) =
    (cont s i : WithBot ℝ) := by
  have hb := flat_ne hs.good s.rest.toNNReal (i+s.cut.2)
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hb
  change quarter (sMax _ _ _ _) = (↑(WithBot.unbotD 0 (quarter
    (sMax s.counts edgeMarks s.rest.toNNReal (i+s.cut.2)))) : WithBot ℝ)
  rw [← hr]
  rfl

end TetrominoDeposition.Sh.Upright.Windows
