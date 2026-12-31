/-
Le Chen. A reader of the second launch misses the first footprint. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Prize
public import TetrominoDeposition.Ring.Edge

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {g : Mark} {c j : ℤ}

private lemma pair_offsets (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell g))
    (hc : c ∈ readers g) (hj : j ∈ footprint g) :
    0 < (L : ℤ) + c - j ∧ ((L : ℤ) + c - j).toNat < 2*L := by
  rcases ha with hL | ⟨hL,hg⟩
  · obtain ⟨_,_⟩ := Finset.mem_Icc.mp (readers_range hc)
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp (footprint_range _ _ hj)
    omega
  · obtain ⟨e,rfl⟩ := hg
    obtain ⟨hf,hr,_⟩ := Cell.cell_data e
    rw [hf,Finset.mem_singleton] at hj
    cases e <;> simp [hr] at hc <;> omega

lemma pair_separate (i : ZMod (2*L)) (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell g))
    (hc : c ∈ readers g) (hj : j ∈ footprint g) :
    twin i + c ≠ i + j := by
  obtain ⟨hl,hu⟩ := pair_offsets ha hc hj
  intro he
  rw [twin_add,add_assoc] at he
  have h : (L : ZMod (2*L)) + c = j := add_left_cancel he
  have hz : (((L : ℤ) + c - j : ℤ) : ZMod (2*L)) = ((0 : ℤ) : ZMod (2*L)) := by
    rw [Int.cast_sub,Int.cast_add,Int.cast_natCast,h,sub_self,Int.cast_zero]
  exact hl.ne' (Landing.offset_cast_inj hl.le le_rfl hu (by omega) hz)

/-- The pair is scanned backwards. If its first edge is covered, its
lifted predecessor lies off the other footprint. -/
lemma pair_unused {a : Letter (2*L)} (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell a.2))
    {x z y r q : ℤ} (hd : Edge (duplicate a) x z r) (he : Edge a z y q) :
    (z = x ∧ r = 0) ∨ (y = z ∧ q = 0) := by
  rcases hd with ⟨b,_,hx,c,hc,hz,_⟩ | ⟨_,hz,hr⟩
  · rcases he with ⟨j,hj,he,_⟩ | ⟨_,hy,hq⟩
    · have hm : (z : ZMod (2*L)) = twin a.1 + c := by
        rw [hz]
        exact lifted_column (a := duplicate a) hx c
      exact False.elim (pair_separate a.1 ha hc hj (hm.symm.trans he.symm))
    · exact .inr ⟨hy,hq⟩
  · exact .inl ⟨hz,hr⟩

end TetrominoDeposition.Ring
