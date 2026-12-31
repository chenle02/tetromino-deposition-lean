/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.WinnerTest
public import TetrominoDeposition.Cell.ParentSelectionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {n : Counts} {α : unitInterval}
  {y i j : ℤ} {u : ℝ} {s t r : Time} {B R : Bits} {W : List Letter}
  {h : Profile ℝ} {Z : Board}

lemma ancestor_wins (hn : good n) (B R : Bits) (u : ℝ) (t : Time) (y : ℤ) :
    winsFrom n B t y u (ancestor u 0 t ((n,B),R) y) := by
  let h := initialLine u
  let C := bestParents n B 0 t h true R
  let p := selected n C (Ioc 0 t) y
  obtain ⟨hp,hm⟩ := (parentSelection.2 n hn B 0 t h true R).2 0 t
    le_rfl bot_le le_rfl (Ioc 0 t) Ioo_subset_Ioc_self Subset.rfl y
  refine ⟨p,hp,rfl,?_⟩
  have hg := profile_max (b:=marks B) (s:=0) (t:=t) (y:=y) hn h
  obtain ⟨q,hq,eq⟩ := hg.1
  apply le_antisymm (hg.2 (mem_image_of_mem _ hp))
  have ht := (hm q hq).1
  rw [flow_init reads_real hn.1 _ _ le_rfl,eq] at ht
  exact ht

lemma ancestor_full (hn : good n) (B R : Bits) (u : ℝ) (hr : r ≤ t) (y : ℤ) :
    let C := bestParents n B 0 t (initialLine u) true R
    ancestor u 0 t ((n,B),R) y =
      (selected n C (Ioc 0 r) (ancestor u r t ((n,B),R) y)).2.1 := by
  intro C
  have hl := (parentSelection.2 n hn B 0 t (initialLine u) true R).1
  have he : Ioc (0:Time) t = Ioc 0 r ∪ Ioc r t :=
    (Ioc_union_Ioc_eq_Ioc bot_le hr).symm
  have ha := (parentSelection.1 n hn B C hl (Ioc 0 t) bddAbove_Ioc).2.2.2.2
  exact (ha _ _ he (fun _ h _ hv => lt_of_le_of_lt h.2 hv.1) y).2.1

lemma same_of_meeting (hn : good n) (hr : r ≤ t)
    (he : ancestor u r t ((n,B),R) 0 = ancestor u r t ((n,B),R) y) :
    sameInput n B t y u := by
  refine ⟨_,ancestor_wins hn B R u t 0,?_⟩
  have hg : ancestor u 0 t ((n,B),R) 0 = ancestor u 0 t ((n,B),R) y := by
    rw [ancestor_full hn B R u hr 0,ancestor_full hn B R u hr y,he]
  rw [hg]
  exact ancestor_wins hn B R u t y

end Competition

end TetrominoDeposition.Cell
