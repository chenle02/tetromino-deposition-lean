/-
Le Chen. Exact reading on both sides of the origin. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

open Selected (HalfJump GoodHalf)

variable {X : AxisZ} {t l r a b : ℝ} {n : ℕ} {z : Tag}

private lemma grid_fwd (ht : 0 < t) :
    Launch X t z ↔ HalfJump X.1 t.toNNReal z := by
  simp only [Launch,HalfJump,ite_eq_left ht,abs_of_pos ht]

private lemma grid_back (ht : t < 0) :
    Launch X t z ↔ HalfJump X.2 (-t).toNNReal z := by
  simp only [Launch,HalfJump,ite_eq_right ht.not_gt,abs_of_neg ht]

/-- The two opposite half-open conventions agree with the open cell on
axes quiet at both of its endpoints. -/
lemma grid_cell (hx : GoodHalf X.1) (hy : GoodHalf X.2) (hlr : l ≤ r)
    (hl : ¬ Launch X l z) (hr : ¬ Launch X r z) :
    0 < gridCount X.1 z l r + gridCount X.2 z (-r) (-l) ↔
      ∃ t ∈ Ioo l r, Launch X t z := by
  have pos (i j : ℕ) : 0 < i+j ↔ 0 < i ∨ 0 < j := by omega
  rw [pos,grid_jump hx z hlr,grid_jump hy z (neg_le_neg hlr)]
  constructor
  · rintro (⟨t,ht,⟨hu,hv⟩,hj⟩ | ⟨t,ht,⟨hu,hv⟩,hj⟩)
    · have hz := (grid_fwd (X := X) ht).mpr hj
      exact ⟨t,⟨hu,hv.lt_of_ne (fun e => hr (e ▸ hz))⟩,hz⟩
    · have hz : Launch X (-t) z := by
        rw [grid_back (neg_neg_of_pos ht),neg_neg]
        exact hj
      have hlt : l ≤ -t := by linarith
      exact ⟨-t,⟨hlt.lt_of_ne (fun e => hl (e.symm ▸ hz)),by linarith⟩,hz⟩
  · rintro ⟨t,⟨hu,hv⟩,hz⟩
    rcases lt_trichotomy t 0 with ht|ht|ht
    · exact Or.inr ⟨-t,neg_pos.mpr ht,⟨neg_lt_neg hv,neg_le_neg hu.le⟩,(grid_back ht).mp hz⟩
    · subst t
      have hu' : 0 < (|(0:ℝ)|).toNNReal := hz.1
      simp at hu'
    · exact Or.inl ⟨t,ht,⟨hu,hv.le⟩,(grid_fwd ht).mp hz⟩

lemma grid_read (hab : a < b) (hx : GoodHalf X.1) (hy : GoodHalf X.2)
    (hq : GridQuiet a b n X) (J : Finset ℤ) : GridExact a b n J X := by
  intro c
  rw [grid,decide_eq_true_eq]
  exact grid_cell hx hy (gridEdge_mono hab n (Nat.le_succ c.1.val)) (hq _ _) (hq _ _)

end TetrominoDeposition.Shells.Interior
