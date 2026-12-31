/-
Le Chen. T:sh-order, I12e. Realize an inserted transition with optimal sides. Adapted
from Exchange.WindowsInsert. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofInsertLe

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Graphical (Counts good Time ring)
open Anchor (axis pre post)
open Exchange.Windows (instant_layer before_iff after_before change_axis insN)

universe u

variable {n : Counts} {r : Time} {s : System} {J : Bool} {c ρ : ℝ} {l i x : ℤ} {g : History}

lemma insert_build (paths : UprightPaths.{u}) (hn : good n) (hr : 0 < r)
    (hh : r ≤ s.hor.toNNReal) (hq : ∀ a, ¬ ring n a r)
    (hc : Cross l i x ρ) (hb : incoming s J n r i ≠ ⊥) :
    ∃ g c, Whole (insN l r n) s.hor.toNNReal g ∧ Starts s J g c ∧
      ((c + pay g:ℝ):WithBot ℝ) = through s J n r i x ρ ∧
      g.site (pre r) = i ∧ g.site (post r) = x := by
  have hr' : -(r:ℝ) < 0 := neg_lt_zero.mpr (NNReal.coe_pos.mpr hr)
  obtain ⟨g1,c,hk,hg,hx,v1⟩ := in_attain paths hn hh hb
  have h1 : Endpoints (axis n) none (pre s.hor.toNNReal) (pre r) g1.start i g1 :=
    ⟨hg,rfl,hx⟩
  obtain ⟨g2,h2,v2⟩ := cross_instant (insert_at hn hr hq) hc
  obtain ⟨g3,_,h3,v3⟩ := out_attain paths hn r x
  obtain ⟨g4,h4,v4⟩ := instant_far (quiet_past hn hq) (after_before.mpr hr') h3
  have m1 := change_axis (Y := axis (insN l r n)) (fun t i e _ h =>
    (insert_off hn hr hq ((after_before.mp h).le.trans hr'.le) (after_before.mp h).ne).symm) h1
  have m4 := change_axis (Y := axis (insN l r n)) (fun t i e h h' =>
    (insert_off hn hr hq (after_before.mp h').le
      (fun e => by rw [e] at h; exact instant_layer.not_ge h)).symm) h4
  obtain ⟨j1,j2,j3⟩ := join_at h2 m4
  obtain ⟨j4,j5,j6⟩ := join_at m1 j1
  refine ⟨_,c,j4.1,hk,?_,j6,?_⟩
  · rw [through,v1,v3,← WithBot.coe_add,← WithBot.coe_add,j5,j2,v4,← v2]
    congr 1; ring
  · have hle : before (-(s.hor.toNNReal:ℝ)) ≤ before (-(r:ℝ)) :=
      before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh))
    have k1 := ((CuttingPlanarity.cutting _).2.2 g1 (g2.join g4) none m1.1.1 j1.1.1
      (m1.1.2.2.trans j1.1.2.1.symm) (m1.2.2.trans j1.2.1.symm)).2.2.2
    rw [j1.1.2.1,j1.1.2.2] at k1
    have k2 := ((CuttingPlanarity.cutting _).1 _ none j4.1.1 (before (-(r:ℝ))) (before 0)
      (.inl rfl) (.inl rfl) ⟨j4.1.2.1 ▸ hle,before_iff.mpr hr'.le,j4.1.2.2.ge⟩).2
        (Shells.after (-(r:ℝ))) ⟨instant_layer.le,after_before.mpr hr'⟩
    rw [k1,j3] at k2
    exact k2.symm

end TetrominoDeposition.Sh.Upright.Windows
