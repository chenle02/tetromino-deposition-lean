/-
L:slope-ages. For one letter, the two updated profiles differ by a constant throughout the
footprint. Book, Chapter 8.
-/
module

public import TetrominoDeposition.LineVariance.VariationArc
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/- These two finite tests use the catalogue in Graphical.Target. In
particular the reader test uses the actual width, not the maximum four. -/
private lemma columns : ∀ g : Mark, ∀ i ∈ Finset.range (Landing.width g),
    (i : ℤ) ∈ footprint g := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma reader_bounds : ∀ g : Mark, ∀ c ∈ readers g,
    -1 ≤ c ∧ c ≤ (Landing.width g : ℤ) := by decide

private lemma width_pos (g : Mark) : 0 < Landing.width g := by
  unfold Landing.width
  omega

private lemma anchor_column (g : Mark) : 0 ∈ footprint g := by
  simpa using columns g 0 (Finset.mem_range.mpr (width_pos g))

variable {g : Mark} {i j : ℤ}

/-- The same reader is available at every written column. The difference
of the two weights comes entirely from the two column tops. -/
private lemma compare_rows (hj : j ∈ footprint g) (hi : i ∈ footprint g)
    (v : Profile ℝ) :
    Cell.realStep g j v - Cell.realStep g i v ≤
      (((rows g j).sup id : ℕ) : ℝ) - (((rows g i).sup id : ℕ) : ℝ) := by
  obtain ⟨c,hc,he⟩ := (Cell.real_row hj v).1
  have hb := (Cell.real_row hi v).2
    (Set.mem_image_of_mem (fun d => v d + (weight g i d : ℝ)) hc)
  simp only [weight, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] at he hb
  linarith only [he, hb]

private lemma constant_gap (hj : j ∈ footprint g) (hi : i ∈ footprint g)
    (v u : Profile ℝ) :
    Cell.realStep g j v - Cell.realStep g j u =
      Cell.realStep g i v - Cell.realStep g i u := by
  apply le_antisymm
  · linarith only [compare_rows hj hi v, compare_rows hi hj u]
  · linarith only [compare_rows hi hj v, compare_rows hj hi u]

variable {L : ℕ} {a : Letter L}

private lemma site_offset (x : ZMod L) {c : ℤ} (hc : -1 ≤ c) :
    Arc.site x (c+1).toNat = x + c := by
  rw [Arc.site, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add,
    Int.cast_one, add_comm (c : ZMod L) 1, ← add_assoc, sub_add_cancel]

private lemma at_anchor (ha : Landing.width a.2 < L) (f : Surface L) :
    launch f a a.1 = Cell.realStep a.2 0 (fun d => f (a.1+d)) := by
  simpa only [Int.cast_zero, add_zero] using on_foot ha (anchor_column a.2) f

/-- Compare at the anchor using a maximizing reader of h, retaining its
lift even when the two exterior readers correspond to the same site. -/
private lemma upper_witness (ha : Landing.width a.2 < L) (h k : Surface L) :
    ∃ i ≤ Landing.width a.2 + 1,
      (launch h a - launch k a) a.1 ≤ (h-k) (Arc.site a.1 i) := by
  have hj := anchor_column a.2
  obtain ⟨c,hc,he⟩ := (Cell.real_row hj (fun d => h (a.1+d))).1
  have hb := (Cell.real_row hj (fun d => k (a.1+d))).2
    (Set.mem_image_of_mem (fun d : ℤ => k (a.1+d) + (weight a.2 0 d : ℝ)) hc)
  obtain ⟨hc₀,hcw⟩ := reader_bounds _ c hc
  refine ⟨(c+1).toNat, by omega, ?_⟩
  rw [site_offset _ hc₀, Pi.sub_apply, Pi.sub_apply]
  rw [at_anchor ha, at_anchor ha, ← he]
  linarith only [hb]

private lemma written (ha : Landing.width a.2 < L) (h k : Surface L)
    (n : ℕ) (hn : 0 < n) (hw : n ≤ Landing.width a.2) :
    (launch h a - launch k a) (Arc.site a.1 n) = (launch h a - launch k a) a.1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hj := columns a.2 m (Finset.mem_range.mpr hw)
  have he (f : Surface L) : launch f a (Arc.site a.1 (m+1)) =
      Cell.realStep a.2 (m : ℤ) (fun d => f (a.1+d)) := by
    have hs := site_offset a.1 (c := (m : ℤ)) (by omega)
    rw [show ((m : ℤ)+1).toNat = m+1 by omega] at hs
    rw [hs, on_foot ha hj]
  rw [Pi.sub_apply, Pi.sub_apply, he, he, at_anchor ha, at_anchor ha]
  exact constant_gap hj (anchor_column a.2) _ _

variable [NeZero L]

/-- A written column has index j+1 in the walk, strictly between 0 and L.
The endpoint L has residue zero and therefore cannot be written. -/
private lemma unwritten (ha : Landing.width a.2 < L) (f : Surface L)
    (n : ℕ) (hn : n ≤ L) (hout : n = 0 ∨ Landing.width a.2 < n) :
    launch f a (Arc.site a.1 n) = f (Arc.site a.1 n) := by
  apply off_foot
  intro j hj he
  obtain ⟨hj₀,hjw⟩ := Landing.footprint_width hj
  rw [← site_offset a.1 (show -1 ≤ j by omega), Arc.site, Arc.site] at he
  have he' := congrArg ZMod.val (add_left_cancel he)
  rw [ZMod.val_natCast_of_lt (show (j+1).toNat < L by omega)] at he'
  rcases hn.eq_or_lt with rfl | hlt
  · rw [ZMod.natCast_self, ZMod.val_zero] at he'
    omega
  · rw [ZMod.val_natCast_of_lt hlt] at he'
    omega

/-- Identity-transform E:variation for any fitting letter. -/
lemma launch_contraction (ha : Landing.width a.2 < L) (h k : Surface L) :
    cyclicVar (launch h a - launch k a) ≤ cyclicVar (h-k) := by
  refine Arc.contract a.1 (width_pos _) ha _ _ ((launch h a - launch k a) a.1)
    (written ha h k) ?_ ?_ (upper_witness ha h k)
  · intro n hn hout
    rw [Pi.sub_apply, unwritten ha h n hn hout, unwritten ha k n hn hout, Pi.sub_apply]
  · obtain ⟨i,hi,he⟩ := upper_witness ha k h
    refine ⟨i,hi,?_⟩
    simp only [Pi.sub_apply] at he ⊢
    linarith only [he]

lemma word_contraction {w : List (Letter L)} (hw : Fits w) (h k : Surface L) :
    cyclicVar (run w h - run w k) ≤ cyclicVar (h-k) := by
  induction w generalizing h k with
  | nil => exact le_rfl
  | cons a w ih =>
    have hw' : Fits w := fun b hb => hw b (List.mem_cons.mpr (.inr hb))
    exact (ih hw' (launch h a) (launch k a)).trans
      (launch_contraction (hw a List.mem_cons_self) h k)

end TetrominoDeposition.LineVariance
