/-
Le Chen. T:sh-order, I11c. Payment is additive across cuts and under clipped partitions. Book,
Chapter 20. Adapts Shells.Diameter.SpliceCut and Shells.Selected.PanelCost.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Payment
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

variable {X : AxisZ} {p q : History} {a b c d : Layer} {v : ℝ} {A : Payment}

lemma score_join (A : Payment) (v : ℝ) (he : p.last = q.first) :
    score A v (p.join q) = score A v p + score A v q := by
  simp only [score, Payment.total, History.join, List.map_append,
    List.sum_append, Int.cast_add, History.duration, he]
  ring

lemma score_cut (A : Payment) (v : ℝ) (h : Cutting X)
    (hp : p.Valid X none) (hc : p.On none c) :
    score A v p = score A v (p.restrict p.first c) + score A v (p.restrict c p.last) := by
  rw [← score_join A v (show (p.restrict p.first c).last = (p.restrict c p.last).first from rfl),
    h.2.1 _ _ hp c hc]

lemma score_zero (A : Payment) (v : ℝ) (p : History) (c : Layer) :
    score A v (p.restrict c c) = 0 := by
  have hf : (p.restrict c c).steps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    have he := of_decide_eq_true (List.mem_filter.mp hd).2
    exact he.1.not_ge he.2
  simp only [score, Payment.total, hf, List.map_nil, List.sum_nil, Int.cast_zero, zero_div]
  change 0 - v*(time c - time c) = 0
  ring

lemma nested_score (A : Payment) (v : ℝ) (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    score A v ((p.restrict a b).restrict c d) = score A v (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  rw [score,score,total_eq A he]
  rfl

lemma prefix_score (A : Payment) (v : ℝ) (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    score A v (p.restrict p.first b) =
      score A v (p.restrict p.first a) + score A v (p.restrict a b) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := score_cut A v h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  exact he.trans (congrArg₂ (· + ·) (nested_score A v p le_rfl hab)
    (nested_score A v p hl le_rfl))

lemma score_three (A : Payment) (v : ℝ) (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    score A v p = score A v (p.restrict p.first a) + score A v (p.restrict a b)
      + score A v (p.restrict b p.last) := by
  rw [← prefix_score A v h hp ha hb hw]
  exact score_cut A v h hp ⟨hb,hw.1.trans hw.2.1,hw.2.2⟩

lemma score_sum (A : Payment) (v : ℝ) (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {n : ℕ}
    (h₀ : p.first = f 0) (hn : p.last = f n) :
    (∑ j ∈ Finset.range n, score A v (p.restrict (f j) (f (j+1)))) = score A v p := by
  let g := fun j => score A v (p.restrict p.first (f j))
  have he (j : ℕ) (hj : j ∈ Finset.range n) :
      score A v (p.restrict (f j) (f (j+1))) = g (j+1) - g j := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (prefix_score A v h hp (hl j) (hl (j+1))
      ⟨h₀.le.trans (hf (Nat.zero_le _)),hf (Nat.le_succ j),
        (hf (Finset.mem_range.mp hj)).trans hn.ge⟩).symm
  rw [Finset.sum_congr rfl he,Finset.sum_range_sub]
  have whole := score_cut A v h hp (show p.On none p.last from ⟨hp.2.1,hp.2.2.1,le_rfl⟩)
  rw [score_zero,add_zero] at whole
  unfold g
  rw [← hn,← h₀,score_zero,sub_zero,← whole]

end TetrominoDeposition.Sh.A3
