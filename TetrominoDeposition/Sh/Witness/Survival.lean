/-
Le Chen. T:sh-order, I12c. An arrival survives a launch and a shift within one site.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Scores

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

open Exchange.PriceSample (shiftArr)
variable {D : CutData}

def finiteArr (D : CutData) := ∀ b, {x | D.arrival b x ≠ ⊥}.Finite

lemma finite_data (hq : d.Quiet) : finiteArr d.data := by
  intro b
  refine ((finite_iUnion fun k : Fin d.list.size =>
    Bar.finite_pval (m := edgeMarks) hq.1 d.r d.H (d.list.site k)).union
    (Bar.finite_pval (m := edgeMarks) hq.1 d.r d.H d.list.j)).subset ?_
  intro y hy
  by_contra he
  simp only [mem_union,mem_iUnion,not_or,not_exists,mem_ofPred_eq,not_not] at he
  exact hy (by simp [CutData.arrival,Datum.data,cutData,he.1,he.2,quarter])

lemma kept (F : ℤ → WithBot ℝ) (g : ℤ → Option Bool) (y : ℤ) :
    F y ≤ shiftArr F g y ∨ F y ≤ shiftArr F g (y-1) := by
  by_cases h : g y = some true
  · right
    have hh := Bar.le_shift_left (F := F) (lab := g) (x := y-1) (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at hh
  · left
    unfold shiftArr
    rw [ite_eq_right h]
    exact le_max_left _ _

lemma retained (hq : d.Quiet) (b : ℝ) (i : ℤ)
    (h : (a:WithBot ℝ) ≤ d.data.arrival b x) :
    ∃ y : ℤ, (y = x ∨ y = x-1) ∧ a + cont d.m d.r y ≤ d.data.updated i b := by
  let F := Bar.launchArr 1 (3/4) i (d.data.arrival b)
  let g := Bar.launchLab (3/4) i (d.data.arrival b) (d.data.labelAt b)
  have hf : {y | F y ≠ ⊥}.Finite := Bar.finite_launch _ _ _ (finite_data hq b)
  have hb := Bar.bdd_total (H := d.data.cont) (Bar.finite_shift (lab := g) hf)
  have key (y) (hy : F x ≤ shiftArr F g y) : a + cont d.m d.r y ≤ d.data.updated i b := by
    have hh : (a:WithBot ℝ) ≤ shiftArr F g y :=
      h.trans ((Bar.le_launchArr (by norm_num : (0:ℝ) ≤ 1)).trans hy)
    have hc : (cont d.m d.r y : WithBot ℝ) = d.data.cont y := cont_coe hq.1 _ _
    have hv : (↑(a + cont d.m d.r y):WithBot ℝ) ≤
        sSup (range fun y => shiftArr F g y + d.data.cont y) := by
      rw [WithBot.coe_add,hc]
      exact (add_le_add hh le_rfl).trans (le_csSup hb ⟨y,rfl⟩)
    change _ ≤ (sSup (range fun y => shiftArr F g y + d.data.cont y)).unbotD 0
    obtain ⟨v,hv'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hv))
    rw [← hv'] at hv ⊢
    exact WithBot.coe_le_coe.mp hv
  rcases kept F g x with he | he
  · exact ⟨x,.inl rfl,key _ he⟩
  exact ⟨_,.inr rfl,key _ he⟩

def Near (d : Datum) (R : ℝ) := ∀ x y : ℤ, |x-d.o.2| ≤ 2 → |y-d.o.2| ≤ 1 →
    |cont d.m d.r x - cont d.m d.r y| ≤ R

lemma lower (hq : d.Quiet) (hn : Near d R) (i : ℤ)
    (hx : |x-d.o.2| ≤ 1) (hy : |y-d.o.2| ≤ 1)
    (ha : (a:WithBot ℝ) ≤ d.data.arrival b x) :
    a + cont d.m d.r y - R ≤ d.data.updated i b := by
  obtain ⟨w,hw,hl⟩ := retained hq b i ha
  have hv := (abs_le.mp (hn w y (by rw [abs_le] at hx ⊢; omega) hy)).1
  linarith only [hv,hl]

end TetrominoDeposition.Sh.Upright.Witness
