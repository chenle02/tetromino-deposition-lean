/-
Le Chen. T:sh-order. First and last affected decisions in a bounded redraw. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.KeyDisjoint
public import TetrominoDeposition.Sh.AnchorTestsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells
open Anchor (pre post path pay used)
open AnchorTest (band)

/-- Only launches in the physical half-open box may change. -/
def Change (n m : Counts) (u v : Time) (i : ℤ) (w : ℝ) : Prop :=
  ∀ (r : Time) (x : ℤ), ¬(ring n x r ↔ ring m x r) → r ∈ Ioc u v ∧ x ∈ band i w

variable {n m : Counts} {u v t s : Time} {p : History} {i : ℤ} {w : ℝ}

lemma Change.symm (h : Change n m u v i w) : Change m n u v i w :=
  fun r x hne => h r x (fun he => hne he.symm)

def affected (n m : Counts) (t s : Time) (p : History) : Set Time :=
  {r | pre t ≤ pre r ∧ post r ≤ pre s ∧
    ¬(ring n (p.site (pre r)) r ↔ ring m (p.site (pre r)) r)}

lemma band_finite (i : ℤ) (w : ℝ) : (band i w).Finite := by
  refine (finite_Icc ⌈(i : ℝ) - w⌉ ⌊(i : ℝ) + w⌋).subset ?_
  intro j hj
  obtain ⟨hl,hr⟩ := abs_le.mp (show |(j : ℝ) - i| ≤ w from hj)
  exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩

lemma Change.finite (h : Change n m u v i w) (hn : regular n) (hm : regular m)
    (t s : Time) (p : History) : (affected n m t s p).Finite := by
  have hs : (⋃ x ∈ band i w, {r | r ≤ v ∧ ring n x r} ∪ {r | r ≤ v ∧ ring m x r}).Finite :=
    (band_finite i w).biUnion fun x _ => ((hn x).2.2.2.1 v).union ((hm x).2.2.2.1 v)
  refine hs.subset ?_
  intro r hr
  obtain ⟨hrv,hband⟩ := h _ _ hr.2.2
  refine mem_iUnion₂.mpr ⟨_,hband,?_⟩
  by_cases he : ring n (p.site (pre r)) r
  · exact .inl ⟨hrv.2,he⟩
  · exact .inr ⟨hrv.2,Classical.byContradiction fun h' => hr.2.2 (iff_of_false he h')⟩

lemma post_le_pre {x y : Time} (h : post x ≤ pre y) : y < x := by
  have h' : -(x : ℝ) ≤ -(y : ℝ) := Prod.Lex.monotone_fst _ _ h
  exact lt_of_le_of_ne (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp h')) (fun e => by
    subst y
    exact (CuttingPlanarity.pre_lt_post _).not_ge h)

lemma pre_lt_post_of_le {x y : Time} (h : y ≤ x) : pre x < post y :=
  lt_of_le_of_lt (Anchor.span_pre h).2.2.1 (CuttingPlanarity.pre_lt_post _)

lemma Change.transfer_before (hn : regular n) (hm : regular m)
    (hp : path n (pre t) (pre s) p) {r : Time} (hl : IsGreatest (affected n m t s p) r) :
    path m (pre t) (pre r) (p.restrict (pre t) (pre r)) := by
  have hrt : -(t : ℝ) ≤ -(r : ℝ) := Prod.Lex.monotone_fst _ _ hl.1.1
  have I : pre r ∈ Icc (pre t) (pre s) :=
    ⟨hl.1.1,(Anchor.pre_le_post _).trans hl.1.2.1⟩
  refine Anchor.transfer hn hm (Anchor.span_pre (NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hrt)))
    (Anchor.cut_path hp (.inl rfl) I).1 ?_
  intro z hz hz'
  rw [CuttingPlanarity.site_piece hp.1.2.2.2.1 ⟨hz,(Anchor.pre_le_post _).trans hz'⟩]
  exact Classical.byContradiction fun he => (post_le_pre hz').not_ge (hl.2 ⟨hz,hz'.trans I.2,he⟩)

lemma Change.transfer_after (hn : regular n) (hm : regular m)
    (hp : path n (pre t) (pre s) p) {r : Time} (hl : IsLeast (affected n m t s p) r) :
    path m (post r) (pre s) (p.restrict (post r) (pre s)) := by
  have I : post r ∈ Icc (pre t) (pre s) :=
    ⟨hl.1.1.trans (Anchor.pre_le_post _),hl.1.2.1⟩
  have J : Anchor.Span (post r) (pre s) :=
    ⟨.inr (.inl rfl),.inl rfl,I.2,(Anchor.pre_le_post s).trans (Anchor.post_zero s)⟩
  refine Anchor.transfer hn hm J (Anchor.cut_path hp J.1 I).2.1 ?_
  intro z hz hz'
  rw [CuttingPlanarity.site_piece hp.1.2.2.2.1 ⟨hz,(Anchor.pre_le_post _).trans hz'⟩]
  exact Classical.byContradiction fun he => (post_le_pre hz).not_ge (hl.2 ⟨I.1.trans hz,hz',he⟩)

end TetrominoDeposition.Sh.Contacts
