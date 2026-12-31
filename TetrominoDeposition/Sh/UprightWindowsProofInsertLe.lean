/-
Le Chen. T:sh-order, I12e. An upper bound by cutting at the two faces of the ring.
Adapted from Exchange.WindowsInsert. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofSides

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

def through (s : System) (J : Bool) (n : Counts) (r : Time) (i x : ℤ) (ρ : ℝ) :=
  incoming s J n r i + (ρ:WithBot ℝ) + outgoing n r x

lemma insert_le (paths : UprightPaths.{u}) (hn : good n) (hr : 0 < r)
    (hh : r ≤ s.hor.toNNReal) (hq : ∀ a, ¬ ring n a r)
    (hg : Whole (insN l r n) s.hor.toNNReal g) (hk : Starts s J g c) :
    ∃ ρ, Cross l (g.site (pre r)) (g.site (post r)) ρ ∧
      ((c + pay g:ℝ):WithBot ℝ) ≤ through s J n r (g.site (pre r)) (g.site (post r)) ρ := by
  have hr' : -(r:ℝ) < 0 := neg_lt_zero.mpr (NNReal.coe_pos.mpr hr)
  obtain ⟨h1,h2,h3⟩ := split_at hg (.inl rfl)
    (before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh))) (before_iff.mpr hr'.le)
  obtain ⟨h4,h5,h6⟩ := split_at h2.1 (.inr (.inl rfl)) instant_layer.le (after_before.mpr hr')
  have hc := instant_cross (insert_at hn hr hq) h4.1
  have e2 : (g.restrict (before (-(r:ℝ))) (before 0)).site (Shells.after (-(r:ℝ))) =
      g.site (Shells.after (-(r:ℝ))) :=
    ((CuttingPlanarity.cutting _).1 g none hg.1 _ _ (.inl rfl) (.inl rfl)
      ⟨hg.2.1 ▸ before_iff.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hh)),before_iff.mpr hr'.le,
        hg.2.2.ge⟩).2 _ ⟨instant_layer.le,after_before.mpr hr'⟩
  rw [h4.2.1,h4.2.2,h2.2.1,e2] at hc
  refine ⟨_,hc,?_⟩
  have m1 := change_axis (Y := axis n) (fun t i e _ h => insert_off hn hr hq
    ((after_before.mp h).le.trans hr'.le) (after_before.mp h).ne) h1
  have m3 := change_axis (Y := axis n) (fun t i e h h' => insert_off hn hr hq
    (after_before.mp h').le (fun e => by rw [e] at h; exact instant_layer.not_ge h)) h5
  obtain ⟨g3,m3,m4⟩ := instant_near (quiet_past hn hq) m3
  have v1 := in_le paths hn hh (J := J) (c := c) (by rw [Starts,m1.2.1]; exact hk) m1.1 m1.2.2
  rw [e2] at m3
  have v3 := out_le paths hn m3
  have hw : (c + pay g:ℝ) = (c + pay (g.restrict (pre s.hor.toNNReal) (before (-(r:ℝ))))) +
      pay ((g.restrict (before (-(r:ℝ))) (before 0)).restrict
        (before (-(r:ℝ))) (Shells.after (-(r:ℝ)))) + pay g3 := by
    rw [h3,h6,m4]; ring
  rw [hw,WithBot.coe_add,WithBot.coe_add]
  exact add_le_add (add_le_add v1 le_rfl) v3

end TetrominoDeposition.Sh.Upright.Windows
