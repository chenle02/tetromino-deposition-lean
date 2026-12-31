/-
Le Chen. Translate each own pair and its middle site together. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.SpatialPrices
public import TetrominoDeposition.Shells.Interior.MidReads

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

variable {a t y w d W : ℝ} {X : AxisZ} {j z : ℤ}

lemma sep_widen (hj : |(j : ℝ)| ≤ W) (h : z ∈ siteWindow y w) :
    z - -j ∈ siteWindow y (w+W) := by
  change |((z - -j : ℤ) : ℝ)-y| ≤ w+W
  rw [Int.cast_sub,Int.cast_neg,sub_neg_eq_add,add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h hj)

lemma sep_shift (hj : |(j : ℝ)| ≤ W)
    (h : z ∈ Mid a t y w d (shiftAxis j X)) :
    z+j ∈ Mid a t y (w+W) d X := by
  obtain ⟨p,⟨hi,he,hp⟩,hz⟩ := h
  have hm := shift_contender (-j) hp
  rw [shift_inverse] at hm
  refine ⟨shiftPath (-j) p,⟨sep_widen hj hi,?_,?_⟩,?_⟩
  · rw [shift_finish]
    exact sep_widen hj he
  · rw [shift_finish]
    exact hm
  · rw [shift_site,hz,sub_neg_eq_add]

def sepHit (a t y w d h : ℝ) (z : ℤ) (X : AxisZ) : Prop :=
  ∃ i ∈ Mid a t y w d X, |(i : ℝ)-z| ≤ 2*h

lemma sep_hit_reads (a t y w d h : ℝ) (z : ℤ) :
    ∃ A, Reads (sepHit a t y w d h z) A := by
  choose E hE _ using mid_reads a t y w d
  let A : Set AxisZ := {X | ∃ i : ℤ, X ∈ E i ∧ |(i:ℝ)-z| ≤ 2*h}
  refine ⟨A, Graphical.test_exists (fun i => (hE i).1.inter (Graphical.test_const _)),?_⟩
  intro X hX
  simp only [A,sepHit,mem_ofPred_eq,fun i => (hE i).2 X hX]

end TetrominoDeposition.Shells.Interior
