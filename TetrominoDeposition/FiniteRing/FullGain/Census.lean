/-
Le Chen. L:full-gain, Step 2. Book, Chapter 7. Count differences before reducing modulo L.
Only the two rectangles can have more differences than columns.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical

def rowGaps (p : Shape) : Finset ℤ :=
  ((piece p).filter fun x => x.2 = pieceHeight (p, false) - 1).biUnion fun x =>
    ((piece p).filter fun y => y.2 = 0).image fun y => x.1 - y.1

def residues (L : ℕ) (p : Shape) : Finset (ZMod L) :=
  (rowGaps p).image fun d : ℤ => (d : ZMod L)

lemma fills_iff (L : ℕ) [NeZero L] (g : Mark) :
    differences L g = Set.univ ↔ residues L g.1 = Finset.univ := by
  rw [Set.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
  unfold residues rowGaps
  apply forall_congr'
  intro b
  constructor
  · rintro ⟨j,k,hj,hk,he⟩
    exact Finset.mem_image.mpr ⟨j-k, Finset.mem_biUnion.mpr
      ⟨(j,pieceHeight g - 1), Finset.mem_filter.mpr ⟨hj,rfl⟩,
        Finset.mem_image.mpr ⟨(k,0), Finset.mem_filter.mpr ⟨hk,rfl⟩, rfl⟩⟩, he⟩
  · intro hb
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hb
    obtain ⟨⟨j,r⟩,hj,h⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨⟨k,s⟩,hk,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hj,hr⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hk
    change r = pieceHeight g - 1 at hr
    change s = 0 at hs
    subst r s
    exact ⟨j,k,hj,hk,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma gap_counts : ∀ p : Shape,
    (rowGaps p).card ≤ Landing.width (p, false) ∨
    (p = 10 ∧ (rowGaps p).card = 3) ∨
    (p = 0 ∧ Landing.width (p, false) = 4 ∧ (rowGaps p).card = 7) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma rectangle_residues :
    residues 3 10 = Finset.univ ∧ residues 5 0 = Finset.univ ∧
    residues 6 0 = Finset.univ ∧ residues 7 0 = Finset.univ := by
  decide

theorem census (L : ℕ) [NeZero L] (hL : 3 ≤ L) (g : Mark) (hw : Landing.width g < L) :
    differences L g = Set.univ ↔ ExceptionalShape L g.1 := by
  rw [fills_iff]
  constructor
  · intro h
    have bound : (residues L g.1).card ≤ (rowGaps g.1).card :=
      Finset.card_image_le (f := fun d : ℤ => (d : ZMod L)) (s := rowGaps g.1)
    rw [h, Finset.card_univ, ZMod.card] at bound
    change Landing.width (g.1, false) < L at hw
    rcases gap_counts g.1 with small | ⟨sq,hs⟩ | ⟨bar,hb,hc⟩
    · exact (hw.not_ge (bound.trans small)).elim
    · exact Or.inl ⟨sq, by omega⟩
    · exact Or.inr ⟨bar, by omega, by omega⟩
  · obtain ⟨h₃,h₅,h₆,h₇⟩ := rectangle_residues
    rintro (⟨sq,rfl⟩ | ⟨bar,hl,hu⟩)
    · rw [sq]
      exact h₃
    · rw [bar]
      rcases (show L = 5 ∨ L = 6 ∨ L = 7 by omega) with rfl | rfl | rfl
      · exact h₅
      · exact h₆
      · exact h₇

end TetrominoDeposition.FiniteRing.Gain
