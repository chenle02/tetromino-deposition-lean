/- Le Chen. D1–D3, IV.1. The square cost adds at every cut. Adapted from
Shells.Variables.PathCost and Shells.ForceEvent. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Target
public import TetrominoDeposition.Shells.Variables.PathCost
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

variable {X : AxisZ} {p q : History} {a b c : Layer}

lemma join_cost (v : ℝ) (h : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  simp only [cost,History.duration,Anchor.pay,History.join,List.length_append,Nat.cast_add,h]
  ring

lemma split_cost (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a p.last) :=
  (congrArg (cost v) (hc.2.1 p none hp a ha)).symm.trans (join_cost v rfl)

lemma cut_cost (hc : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (hb : p.On none b) (hc' : p.On none c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hv := Variables.cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On none b := ⟨hb.1,hab,hbc⟩
  rw [split_cost hc hv h v]
  change cost v ((p.restrict a c).restrict a b) + cost v ((p.restrict a c).restrict b c) = _
  rw [Variables.cut_cut hc hp ha hc' le_rfl hab hbc, Variables.cut_cut hc hp ha hc' hab hbc le_rfl]

lemma restrict_self (p : History) (c : Layer) (v : ℝ) : cost v (p.restrict c c) = 0 := by
  simp [cost, History.duration, Anchor.pay, History.restrict]

lemma instant_cost (hp : p.Valid X none) (he : time p.first = time p.last) (v : ℝ) :
    |cost v p| ≤ 2 := by
  rw [cost, History.duration, he, sub_self, mul_zero, zero_sub, abs_neg,
    Anchor.pay, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Variables.instant_length hp he

end TetrominoDeposition.Sh.Crossing.Confined.Gain
