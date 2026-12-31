/-
Le Chen. The range on the full duration and cost on each eighth. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CylSlice
public import TetrominoDeposition.Shells.Interior.CylConfined
public import TetrominoDeposition.Shells.Interior.InteriorLine
public import TetrominoDeposition.Shells.Diameter.SpliceCut
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (RangeCost slab splice_start)

def Controlled (a t y w b v d : ℝ) (J : Set ℤ) (X : AxisZ) : Prop :=
  ∀ p, Own a t y w b X p → p.Confined none J ∧
    BoxCrossing v (a+t/8) (a+t/8+t/8) d J X
      (p.restrict (before (a+t/8)) (after (a+t/8+t/8))) ∧
    BoxCrossing v (a+3*t/4) (a+3*t/4+t/8) d J X
      (p.restrict (before (a+3*t/4)) (after (a+3*t/4+t/8)))

variable {X : AxisZ} {p : History} {a t s K C y v : ℝ} {S : Scales}

lemma control_range (hx : Cutting X) (ht : 0 < t) (hp : slab a t X p)
    (hi : p.start ∈ siteWindow y (K*S.W t)) (hr : RangeCost S v (t/8) C p) :
    p.Confined none (siteWindow y ((C+K)*S.W t)) := by
  have ha : p.On none p.first := ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
  have hb : p.On none p.last := ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
  have htime : time p.last - time p.first = t := by
    rw [hp.2.2,hp.2.1]
    exact add_sub_cancel_left a t
  intro c hc
  have hd := (hr _ _ ha hb hp.1.2.2.1 (by rw [htime]; linarith)).2 c _ hc ha hc.2 ha.2
  rw [htime,← splice_start hx hp.1] at hd
  change |(p.site c : ℝ)-y| ≤ _
  rw [add_mul]
  exact (abs_sub_le _ (p.start:ℝ) _).trans (add_le_add hd hi)

lemma control_box {J : Set ℤ} (hx : Cutting X) (hp : slab a t X p)
    (hs : Slice a t s (t/8)) (hw : p.Confined none J) (hr : RangeCost S v (t/8) C p) :
    BoxCrossing v s (s+t/8) (C*S.B (t/8)) J X (cylPiece s (t/8) p) := by
  have h := hs.within hp
  refine ⟨⟨(hs.restrict hx hp).1,?_⟩,
    cyl_restrict hx hp.1 hw (.inl rfl) (.inr (.inl rfl)) h⟩
  have he : time (after (s+t/8)) - time (before s) = t/8 := add_sub_cancel_left s _
  have hu := (hr (before s) (after (s+t/8))
    ⟨.inl rfl,h.1,h.2.1.trans h.2.2⟩ ⟨.inr (.inl rfl),h.1.trans h.2.1,h.2.2⟩
    h.2.1 he.ge).1
  rw [he] at hu
  exact (le_abs_self _).trans hu

end TetrominoDeposition.Shells.Interior
