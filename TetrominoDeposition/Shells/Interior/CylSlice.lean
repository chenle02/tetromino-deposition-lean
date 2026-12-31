/-
Le Chen. A piece and its exterior tables. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylCompete
public import TetrominoDeposition.Shells.Interior.ExitPiece

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- The closed piece includes every layer at either cut. -/
structure Slice (a T s l : ℝ) : Prop where
  left : a ≤ s
  pos : 0 < l
  right : s+l ≤ a+T

def cylPiece (s l : ℝ) (p : History) :=
  p.restrict (before s) (after (s+l))

structure CylLedger (a T y W w s l : ℝ) (X : AxisZ) (U V : CylTable) : Prop where
  cut : Cutting X
  fin : FiniteSearch X
  slice : Slice a T s l
  firstTable : tableAt (before a) (before s) (siteWindow y W) X U
  lastTable : tableAt (after (s+l)) (after (a+T)) (siteWindow y W) X V
  inside : ExitPiece s l y W w X

variable {a T s l : ℝ} {p : History} {X : AxisZ}

lemma cyl_before {a b : ℝ} (h : a ≤ b) : before a ≤ before b :=
  Prod.Lex.toLex_le_toLex.mpr ((lt_or_eq_of_le h).imp_right fun he => ⟨he,le_rfl⟩)

lemma cyl_after {a b : ℝ} (h : a ≤ b) : after a ≤ after b :=
  Prod.Lex.toLex_le_toLex.mpr ((lt_or_eq_of_le h).imp_right fun he => ⟨he,le_rfl⟩)

lemma Slice.within (h : Slice a T s l) (hp : slab a T X p) :
    p.Within (before s) (after (s+l)) :=
  ⟨hp.2.1.trans_le (cyl_before h.left),
    (cyl_before (le_add_of_nonneg_right h.pos.le)).trans (splice_before_lt_after _).le,
    (cyl_after h.right).trans_eq hp.2.2.symm⟩

lemma Slice.restrict (h : Slice a T s l) (hc : Cutting X) (hp : slab a T X p) :
    slab s l X (cylPiece s l p) ∧
    (cylPiece s l p).start = p.site (before s) ∧
    (cylPiece s l p).finish = p.site (after (s+l)) :=
  splice_restrict hc hp.1 (.inl rfl) (.inr (.inl rfl)) (h.within hp)

lemma Slice.site (h : Slice a T s l) (hc : Cutting X) (hp : slab a T X p)
    {c : Layer} (he : c ∈ Icc (before s) (after (s+l))) :
    (cylPiece s l p).site c = p.site c :=
  (hc.1 p none hp.1 _ _ (.inl rfl) (.inr (.inl rfl)) (h.within hp)).2 c he

lemma Slice.window (h : Slice a T s l) (hc : Cutting X) (hp : slab a T X p)
    {J : Set ℤ} (hw : p.Confined none J) :
    (cylPiece s l p).start ∈ J ∧ (cylPiece s l p).finish ∈ J := by
  obtain ⟨hl,hh,hr⟩ := h.within hp
  obtain ⟨_,h₁,h₂⟩ := h.restrict hc hp
  rw [h₁,h₂]
  exact ⟨hw _ ⟨.inl rfl,hl,hh.trans hr⟩,hw _ ⟨.inr (.inl rfl),hl.trans hh,hr⟩⟩

end TetrominoDeposition.Shells.Interior
