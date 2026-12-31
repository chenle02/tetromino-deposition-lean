/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FilteredLists
public import TetrominoDeposition.Cell.WindowWordsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W A D Y : List (Label L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}

lemma atom_sum {E : Type} [Countable E] {f : Ω → E} (hc : MeasurableSet C)
    (hf : ∀ x, MeasurableSet {ω | f ω = x}) :
    P.real C = ∑' x, P.real {ω | ω ∈ C ∧ f ω = x} := by
  let D := fun x => {ω | ω ∈ C ∧ f ω = x}
  have hd : Pairwise (fun x y => Disjoint (D x) (D y)) := by
    intro x y hxy
    exact Set.disjoint_left.mpr fun _ hx hy => hxy (hx.2.symm.trans hy.2)
  have he : C = ⋃ x, D x := by ext ω; simp [D]
  conv_lhs => rw [he,measureReal_def,measure_iUnion hd (fun x => hc.inter (hf x)),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  rfl

lemma one_column_mass (g : MarkedClocks α P N B) (h : Time) :
    ∑' w : List (Label 1), wordMass α h w = 1 := by
  let F := fun ω => windowWord 0 1 (N ω) (B ω) 0 h
  let : MeasurableSpace (List (Label 1)) := ⊤
  let : MeasurableSingletonClass (List (Label 1)) := ⟨fun _ => trivial⟩
  obtain ⟨_,hm,_,hl⟩ := (windowWords 0 1 0 h h bot_le le_rfl).2 α Ω P N B g
  have hF : Measurable F := hm
  have ht := atom_sum (P:=P) (f:=F) MeasurableSet.univ
    (fun w => hF (measurableSet_singleton w))
  rw [probReal_univ] at ht
  refine (tsum_congr fun w => ?_).trans ht.symm
  have hb (n : Counts) (b : Bits) (s : Time) : windowWord 0 1 n b s s = [] := by simp [windowWord]
  have he : wordMass α 0 ([] : List (Label 1)) = 1 := by simp [wordMass]
  simpa only [F,hb,true_and,and_true,mem_univ,tsub_zero,tsub_self,he,one_mul,mul_one]
    using (hl [] w []).symm

/-- Read just the marks in the reserved column. -/
def reserved (i : ZMod L) (W : List (Label L)) : List (Label 1) :=
  (W.filter fun z => z.1 == i).map fun z => (0,z.2)

def atSite (i : ZMod L) (w : List (Label 1)) : List (Label L) := w.map fun z => (i,z.2)

omit [NeZero L] in
lemma reserved_iff (i : ZMod L) (W : List (Label L)) (w : List (Label 1)) :
    reserved i W = w ↔ W.filter (fun z => z.1 == i) = atSite i w := by
  have hr : atSite i (reserved i W) = W.filter fun z => z.1 == i := by
    unfold atSite reserved
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro z hz
    exact Prod.ext ((beq_iff_eq.mp (List.mem_filter.mp hz).2).symm) rfl
  constructor
  · intro he
    rw [← he,hr]
  · intro he
    unfold reserved
    rw [he,atSite,List.map_map]
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro z _
    exact Prod.ext (Subsingleton.elim _ _) rfl

omit [NeZero L] in
lemma factor_reserved (i : ZMod L) (w : List (Label 1)) (α : unitInterval) (h : Time) :
    Real.exp (-(h:ℝ)) * listFactor α h (atSite i w) = wordMass α h w := by
  rw [word_factor]
  simp [listFactor,marksProduct,atSite,comp_def]

end Competition

end TetrominoDeposition.Cell
