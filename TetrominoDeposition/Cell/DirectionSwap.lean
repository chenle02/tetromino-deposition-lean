module

public import TetrominoDeposition.Cell.DirectionWinners
public import TetrominoDeposition.Cell.DirectionGap
public import TetrominoDeposition.Exchange.Proof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {n : Counts} {m : Marks} {t : Time} {z Y y q k : ℤ} {h : ℝ}

/-- Difference in the gains from changing slope at two outputs. -/
def diff (n : Counts) (m : Marks) (t : Time) (h : ℝ) (y : ℤ) :=
  (height n m t h y - height n m t 0 y) -
    (height n m t h 0 - height n m t 0 0)

lemma cross (hn : good n) (ha : 0 < h*y) (hr : h*z < h*Y)
    (hl : q ∈ weightsAt n m 0 t Y 0) (hd : k ∈ weightsAt n m 0 t z y) :
    ∃ a b : ℤ, a ∈ weightsAt n m 0 t z 0 ∧ b ∈ weightsAt n m 0 t Y y ∧
      (a:ℝ) + b = q + (k:ℝ) := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hd⟩ := hd
  rcases mul_pos_iff.mp ha with ⟨hp,hy⟩ | ⟨hp,hy⟩
  · have hY : z < Y := Int.cast_lt.mp (lt_of_mul_lt_mul_left hr hp.le)
    obtain ⟨l',r',a,b,hl',hr',eq⟩ :=
      Exchange.exchangeStarts n m hn.1 0 t bot_le 0 y (Int.cast_pos.mp hy)
        l r Y z q k hl hd hY.le
    exact ⟨a,b,⟨l',hl'⟩,⟨r',hr'⟩,by exact_mod_cast eq⟩
  · have hY : Y < z := by
      by_contra! hle
      exact hr.not_ge (mul_le_mul_of_nonpos_left (Int.cast_le.mpr hle) hp.le)
    have hy' : y < 0 := by exact_mod_cast hy
    obtain ⟨r',l',b,a,hr',hl',eq⟩ :=
      Exchange.exchangeStarts n m hn.1 0 t bot_le y 0 hy'
        r l z Y k q hd hl hY.le
    exact ⟨a,b,⟨l',hl'⟩,⟨r',hr'⟩,by exact_mod_cast (show a+b=q+k by omega)⟩

/-- Exchanging continuations produces a path from the displaced input
to zero, with ordinary loss bounded by the difference of gains. -/
lemma swap_loss (hn : good n) (ha : 0 < h*y) (hr : h*z < h*Y)
    (hl : q ∈ weightsAt n m 0 t Y 0) (hd : k ∈ weightsAt n m 0 t z y)
    (hq : (q:ℝ) + h*Y = height n m t h 0) (hk : (k:ℝ) = height n m t 0 y) :
    ∃ a : ℤ, a ∈ weightsAt n m 0 t z 0 ∧
      height n m t 0 0 - a ≤ diff n m t h y := by
  obtain ⟨a,b,ha',hb,he⟩ := cross hn ha hr hl hd
  refine ⟨a,ha',exchanged_loss (h := h) (Y := Y) he ?_ ?_⟩
  · rw [hk,sub_add_cancel]
    exact ht_offer hn hb _
  · rw [hq]

lemma diff_nonneg (hn : good n) (m : Marks) (t : Time) (ha : 0 < h*y) :
    0 ≤ diff n m t h y := by
  obtain ⟨Y,q,hl,hq⟩ := ht_winner hn m t h 0
  obtain ⟨z,k,hd,hk⟩ := flat_winner hn m t y
  rcases le_or_gt (h*Y) (h*z) with hr|hr
  · unfold diff
    linarith [ht_offer hn hd h, flat_offer hn hl]
  obtain ⟨a,hw,hb⟩ := swap_loss hn ha hr hl hd hq hk
  exact (sub_nonneg.mpr (flat_offer hn hw)).trans hb

end TetrominoDeposition.Cell.Direction
