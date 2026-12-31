/-
Le Chen. T:sh-order, I12e. Read each physical winning site with the original offers in
book units. The singleton has zero offer. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofMaximizers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Counts good Time)
open Bar (pval sMax edgeMarks winSitesA winSitesJ mABot mJBot)
open FamilyProof (four four_add four_coe four_list four_quarter)

variable {n : Counts} {s : System} {J : Bool} {v : Time} {w y x : ℤ} {c : ℝ}

def sites (s : System) (J : Bool) (n : Counts) (v : Time) : Set ℤ :=
  if J then winSitesA n edgeMarks s.hor.toNNReal (uprightOffers s.list) v
  else winSitesJ n edgeMarks s.hor.toNNReal (uprightOffers s.list) v

def via (s : System) (n : Counts) (v : Time) (w y x : ℤ) (c : ℝ) : WithBot ℝ :=
  (c:WithBot ℝ) + quarter (pval n edgeMarks 0 v x w) +
    quarter (pval n edgeMarks v s.hor.toNNReal w y)

lemma via_iff : via s n v w y x c = total s J n ↔
    (↑(4*c):WithBot ℝ) + pval n edgeMarks 0 v x w + pval n edgeMarks v s.hor.toNNReal w y =
      if J then mABot n edgeMarks s.hor.toNNReal (uprightOffers s.list)
      else mJBot n edgeMarks s.hor.toNNReal (uprightOffers s.list) := by
  have ht : four (total s J n) =
      if J then mABot n edgeMarks s.hor.toNNReal (uprightOffers s.list)
      else mJBot n edgeMarks s.hor.toNNReal (uprightOffers s.list) := by
    cases J
    · exact four_quarter _
    · exact (four_list s.list.offer (fun k => sMax n edgeMarks s.hor.toNNReal
        (s.list.site k))).symm
  rw [← four.injective.eq_iff,ht,via,four_add,four_add,four_coe,four_quarter,four_quarter]

lemma sites_iff : w ∈ sites s J n v ↔
    ∃ y c x, offer s J (y - s.cut.2) c ∧ via s n v w y x c = total s J n := by
  simp only [via_iff,offer,sub_add_cancel]
  cases J
  · simp only [Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨s.list.j,0,x,⟨rfl,rfl⟩,by rw [mul_zero,WithBot.coe_zero,zero_add]; exact hx⟩
    · rintro ⟨y,c,x,⟨rfl,rfl⟩,hx⟩
      rw [mul_zero,WithBot.coe_zero,zero_add] at hx
      exact ⟨x,hx⟩
  · simp only [ite_true]
    constructor
    · rintro ⟨k,x,hx⟩
      exact ⟨s.list.site k,s.list.offer k,x,⟨k,rfl,rfl⟩,hx⟩
    · rintro ⟨y,c,x,⟨k,rfl,rfl⟩,hx⟩
      exact ⟨k,x,hx⟩

lemma via_le (hn : good n) (hv : v ≤ s.hor.toNNReal) (ho : offer s J (y - s.cut.2) c) :
    via s n v w y x c ≤ total s J n := by
  have h := ((Bar.Winner.free hn edgeMarks v w).2 ⟨x,rfl⟩)
  have h1 := (add_le_add h le_rfl).trans (Bar.Winner.through hn hv w y)
  have h2 := quarter_mono h1
  have h3 (a b : WithBot ℝ) : quarter (a+b) = quarter a + quarter b := by
    apply four.injective
    rw [four_add,four_quarter,four_quarter,four_quarter]
  rw [h3] at h2
  refine le_trans ?_ (choose_le ho)
  rw [via,add_assoc,sub_add_cancel]
  exact add_le_add le_rfl h2

end TetrominoDeposition.Sh.Upright.Windows
