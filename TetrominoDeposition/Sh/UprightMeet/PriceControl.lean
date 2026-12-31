/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Window
public import TetrominoDeposition.Sh.UprightMeet.RallyScore
public import TetrominoDeposition.Sh.UprightMeet.PieceCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

open PanelShift
open Diameter (slab)

variable {S : Scales} {g : ℝ → ℝ} {X : Cell.AxisZ} {n : Counts} {T s A H : ℝ} {p : History}

lemma piece_cost (hS : S.Physical g) (hm : Matches T X n) (hs : S.t₀ ≤ s)
    (ha : A ≤ H) {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}
    (hp : Near X 0 T (Free site offer) (S.B s) p)
    (he : EntryBounds S (g 0) s 1 A n (before (-T)) (after 0) p.start none) :
    PieceCost S (g 0) s H p := by
  have hc : Portions S (g 0) s A (carry (-T) p) := by
    apply he.2 _ ⟨hm.inside hp.1,rfl,by simp⟩
    intro q hq
    have hh := near_own hp (hm.outside hq.1) hq.2.1
    rw [translate_pay] at hh
    rw [translate_pay,one_mul,add_comm]
    exact sub_le_iff_le_add.mp hh
  intro b c hb hd hu ht
  have hw := hc _ _ (translate_on (-T) hb) (translate_on (-T) hd) (slide_le.mpr hu)
    (ht.trans_eq (translate_time _ _ _).symm)
  have hr := (abs_le.mp hw.1).2
  rw [translate_cost,translate_time] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right ha
    (hS.pos _ (lt_of_lt_of_le zero_lt_one (hS.t₀_ge.trans (hs.trans ht)))).le)

end TetrominoDeposition.Sh.Upright.Trace.Meet
