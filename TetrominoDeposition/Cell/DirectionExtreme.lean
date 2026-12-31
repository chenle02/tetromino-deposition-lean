module

public import TetrominoDeposition.Cell.DirectionSelect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {n : Counts} {m : Marks} {t : Time} {a : ℝ} {x q : ℤ}

/-- Specification using realized weights, so the comparison path need
not maximize the reward at its input. -/
structure Extreme (n : Counts) (m : Marks) (t : Time) (a : ℝ) (τ : Bool) (p : ℤ × ℤ) : Prop where
  actual : p.2 ∈ weightsAt n m 0 t p.1 0
  close : height n m t 0 0 ≤ (p.2:ℝ) + a
  bound : ∀ x q : ℤ, q ∈ weightsAt n m 0 t x 0 →
    height n m t 0 0 ≤ (q:ℝ) + a → orient τ x ≤ orient τ p.1

lemma at_zero : (x,q) ∈ choices n m 0 (initialWindow t) .output ↔
    passage n m 0 t x 0 = ↑q := by
  simp [choices,initialWindow,EndFixed.start,EndFixed.finish]

lemma best_at (hn : good n) (hq : q ∈ weightsAt n m 0 t x 0) :
    ∃ r : ℤ, (x,r) ∈ choices n m 0 (initialWindow t) .output ∧ q ≤ r := by
  have hh := best_weight hn bot_le hq
  obtain ⟨r,he,_⟩ := optimal_weight hn bot_le (ne_bot_of_gt
    ((WithBot.bot_lt_coe q).trans_le hh))
  rw [he,WithBot.coe_le_coe] at hh
  exact ⟨r, at_zero.mpr he,hh⟩

lemma selected (hn : good n) (hd : exactDepth n) (m : Marks) (t : Time)
    (ha : 0 ≤ a) (τ : Bool) : Extreme n m t a τ (select t a τ (n,m)) := by
  obtain ⟨⟨hp,hmax⟩,he⟩ := outer_pick hn hd m t ha τ
  refine ⟨((passage_coe hn bot_le).mp (at_zero.mp hp)).1,?_,?_⟩
  · obtain ⟨z,k,hk,eq⟩ := flat_winner hn m t 0
    obtain ⟨r,hr,hle⟩ := best_at hn hk
    rw [← eq]
    exact le_trans (Int.cast_le.mpr hle) (hmax _ hr)
  · intro i k hk hl
    obtain ⟨r,hr,hle⟩ := best_at hn hk
    refine he (i,r) ⟨hr,?_⟩
    rintro ⟨j,b⟩ hb
    exact (flat_offer hn ((passage_coe hn bot_le).mp (at_zero.mp hb)).1).trans
      (hl.trans (add_le_add (Int.cast_le.mpr hle) le_rfl))

end TetrominoDeposition.Cell.Direction
