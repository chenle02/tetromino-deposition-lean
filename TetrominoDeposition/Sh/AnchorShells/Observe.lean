/-
Le Chen. Square IV.2. Recover the site on the required side of the cut, including both
relative layers at time zero. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.NearZero
public import TetrominoDeposition.Sh.AnchorShells.Connect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (nearTime nearSite time_mono earlier before_after before_layer after_layer)
open Cell (AxisZ)

variable {d : Data} {z : Cut} {X : AxisZ} {n : Counts} {a b c : Layer}
  {p q u : History} {v r K Z δ η B W H R L : ℝ} {o : ZeroOption}

lemma observe
    (hr : 0 < r) (hη : 0 < η) (hw : 0 ≤ W) (hL : 1 ≤ L)
    (hl : 58*r ≤ z.1) (hu : z.1+58*r ≤ d.T) (hz : z.1 ∈ Icc (0:ℝ) d.T)
    (hp : (carry (-origin d z) (-z.2) p).Across X none
      (moveLayer (-origin d z) (pre d.T)) (after 0))
    (hu' : u.Across X o (moveLayer (-origin d z) (pre d.T))
      (moveLayer (-origin d z) (post 0)))
    (ctl : Variables.Square.Controlled u o v (56*r) (L*W) (L*B) (δ*r) (η*W))
    (xp : |(p.finish:ℝ)-z.2| ≤ W) (xq : |(q.start:ℝ)-z.2| ≤ W)
    (ep : u.site (before 0) = (carry (-origin d z) (-z.2) p).finish)
    (eq : u.site (after 0) = (carry (-origin d z) (-z.2) q).start)
    (left : ∀ c ∈ Icc (moveLayer (-origin d z) (pre d.T)) (before 0),
      u.site c = (carry (-origin d z) (-z.2) p).site c)
    (right : ∀ c ∈ Icc (after 0) (moveLayer (-origin d z) (post 0)),
      u.site c = (carry (-origin d z) (-z.2) q).site c)
    (hc : IsLayer none c) (ht : |time c| ≤ 8*r) :
    let x := if time c ≤ 0 then p.site ((trial d n z).place c) else q.site ((trial d n z).place c)
    let y := if time c ≤ 0 then p.finish else q.start
    |(x:ℝ)-y| ≤ (L+1)*W ∧ (|time c| ≤ δ*r → |(x:ℝ)-y| ≤ η*W) := by
  have h := in_center hr hl hu ht
  have hon := on_across hu' (Variables.layer_all hc o) h.1 h.2
  have side (a : Layer) (ha : IsLayer o a) (he : time a = 0) (hx : |(u.site a:ℝ)| ≤ W) :=
    to_zero ctl hon ht (on_across hu' ha
      (in_center hr hl hu (show |time a| ≤ 8*r by rw [he,abs_zero];positivity)).1
      (in_center hr hl hu (show |time a| ≤ 8*r by rw [he,abs_zero];positivity)).2) he hx
  dsimp only
  rcases lt_trichotomy (time c) 0 with he|he|he
  · rw [ite_eq_left he.le,ite_eq_left he.le]
    have hs := side _ (before_layer _ _) rfl
      (by rw [ep,carry_finish,Int.cast_add,Int.cast_neg,← sub_eq_add_neg]; exact xp)
    rw [left c ⟨h.1,(earlier (a := c) (b := before 0) he).le⟩,ep,site_place (n := n) hz,carry_finish,
      Int.cast_sub,Int.cast_add,Int.cast_neg,← sub_eq_add_neg,sub_sub_sub_cancel_right] at hs
    exact hs
  · rw [ite_eq_left he.le,ite_eq_left he.le]
    have hh := Variables.Square.at_zero_finish hp he
    rw [site_place (n := n) hz,carry_finish,← sub_eq_add_neg] at hh
    rw [sub_left_inj.mp hh,sub_self,abs_zero]
    exact ⟨mul_nonneg (by linarith) hw,fun _ => mul_nonneg hη.le hw⟩
  · rw [ite_eq_right he.not_ge,ite_eq_right he.not_ge]
    have hs := side _ (after_layer _ _) rfl
      (by rw [eq,carry_start,Int.cast_add,Int.cast_neg,← sub_eq_add_neg]; exact xq)
    rw [right c ⟨(earlier (a := after 0) (b := c) he).le,h.2⟩,eq,site_place (n := n) hz,carry_start,
      Int.cast_sub,Int.cast_add,Int.cast_neg,← sub_eq_add_neg,sub_sub_sub_cancel_right] at hs
    exact hs

end TetrominoDeposition.Sh.AnchorShell
