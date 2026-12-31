/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Cut and paste with
physical reward, following Shells.Variables.PathCost, Slice and Replacement.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryTarget
public import TetrominoDeposition.Shells.Variables.PathCost

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Cell (AxisZ)

variable {X : AxisZ} {p q : History} {a b c d : Layer} {x y z : ℤ}
  (add : Bar.BarRewardJoin)
include add

lemma joined (v : ℝ) (h : p.last = q.first) :
    cost v (p.join q) = cost v p + cost v q := by
  simp only [cost, pay]
  rw [add p q]
  simp only [History.duration, History.join, Int.cast_add, h]
  ring

lemma split_cost (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a p.last) :=
  (congrArg (cost v) (hc.2.1 p none hp a ha)).symm.trans (joined add v rfl)

lemma cut_sum (hc : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (hb : p.On none b) (hc' : p.On none c)
    (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hv := cut_valid hc hp ha hc' (hab.trans hbc)
  have h : (p.restrict a c).On none b := ⟨hb.1,hab,hbc⟩
  rw [split_cost add hc hv h v]
  change cost v ((p.restrict a c).restrict a b) + cost v ((p.restrict a c).restrict b c) = _
  rw [cut_cut hc hp ha hc' le_rfl hab hbc, cut_cut hc hp ha hc' hab hbc le_rfl]

lemma three (hc : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (hb : p.On none b) (hab : a ≤ b) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a b) +
      cost v (p.restrict b p.last) := by
  rw [split_cost add hc hp hb v, cut_sum add hc hp (on_first hp) ha hb ha.2.1 hab v]

lemma splice (hc : Cutting X) {l m r : History} {i : ℤ}
    (hl : Endpoints X none a b i x l) (hm : Endpoints X none b c x y m)
    (hr : Endpoints X none c d y z r) (v : ℝ) :
    ∃ q, Endpoints X none a d i z q ∧ cost v q = cost v l + cost v m + cost v r := by
  have hmid := join_endpoints hc hl hm
  exact ⟨_,join_endpoints hc hmid hr,
    (joined add v (hmid.1.2.2.trans hr.1.2.1.symm)).trans
    (congrArg (· + cost v r) (joined add v (hl.1.2.2.trans hm.1.2.1.symm)))⟩

end TetrominoDeposition.Sh.Upright.Ordinary
