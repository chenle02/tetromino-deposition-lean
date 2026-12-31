/-
Le Chen. The negative half reads exactly the occupied anchor and mark. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Window
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

abbrev axis (n : Counts) (b : Cell.Bits) (u : Cell.RecordZ) : Cell.AxisZ :=
  (u, Cell.storeField (Cell.fieldOf n b))

abbrev colour (n : Counts) (b : Cell.Bits) (i : ℤ) (r : Time) :=
  b (i, leftLim (n i) r)

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {i : ℤ} {r s : Time}

lemma launch_iff (hn : regular n) (e : Bool) :
    Launch (axis n b u) (-(r : ℝ)) (i,e) ↔ ring n i r ∧ colour n b i r = e := by
  have hr : 0 ≤ (r : ℝ) := r.2
  simp only [Launch, ite_eq_right (not_lt.mpr (neg_nonpos.mpr hr)), abs_neg,
    abs_of_nonneg hr, Real.toNNReal_coe, Cell.storeField, Cell.fieldOf,
    Int.toNat_natCast]
  exact Cell.stream_ring hn b e

lemma required_at (hn : regular n) (hr : ring n i r) :
    Required (axis n b u) none i (pre r) (post r) (some (i,colour n b i r)) :=
  .inl ⟨-(r : ℝ),_,(launch_iff hn _).mpr ⟨hr,rfl⟩,rfl,rfl,rfl⟩

/-- The final pre-layer excludes every launch at the physical lower endpoint.
In particular, a required decision never reads the first half. -/
lemma required_time (hn : regular n) {x y : Layer} {z : Option Cell.Tag}
    (hy : y ≤ pre s) (h : Required (axis n b u) none i x y z) :
    ∃ r : Time, s < r ∧ ring n i r ∧ x = pre r ∧ y = post r ∧
      z = some (i,colour n b i r) := by
  simp only [Required, reduceCtorEq, false_and, exists_false, or_false] at h
  obtain ⟨t,e,hL,rfl,rfl,rfl⟩ := h
  have ht := after_le_before.mp hy
  let r := (-t).toNNReal
  have eq : -(r : ℝ) = t := by
    rw [show (r : ℝ) = -t from Real.coe_toNNReal _ (neg_nonneg.mpr
      (ht.le.trans (neg_nonpos.mpr s.2))), neg_neg]
  rw [← eq] at hL
  obtain ⟨hr,hb⟩ := (launch_iff hn e).mp hL
  refine ⟨r,?_,hr,?_,?_,?_⟩
  · exact post_le_pre.mp (by rw [post,eq]; exact hy)
  · rw [pre,eq]
  · rw [post,eq]
  · rw [hb]

end TetrominoDeposition.Shells.PassageAgreement
