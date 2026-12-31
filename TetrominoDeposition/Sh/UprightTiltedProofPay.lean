/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Every cut on a common
face preserves the bar reward. Adapted from Shells.Diameter.SpliceCut, SpliceSum and
Shells.Selected.PanelCost.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedTarget
public import TetrominoDeposition.Sh.UprightSlabCostsProofLowerBins
public import TetrominoDeposition.Shells.Tilted.Compact

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma join_pay (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay, Bar.historyReward, History.join, add_div]

lemma cut_pay (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    Upright.pay p = Upright.pay (p.restrict p.first a) + Upright.pay (p.restrict a p.last) := by
  rw [← join_pay,h.2.1 p none hp a ha]

lemma nested_pay (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    Upright.pay ((p.restrict a b).restrict c d) = Upright.pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [pay,Bar.historyReward,he]

lemma three_pay (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    Upright.pay p = Upright.pay (p.restrict p.first a) + Upright.pay (p.restrict a b) +
      Upright.pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := cut_pay h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change Upright.pay (p.restrict p.first b) =
    Upright.pay ((p.restrict p.first b).restrict p.first a) +
    Upright.pay ((p.restrict p.first b).restrict a b) at he
  rw [nested_pay p le_rfl hab,nested_pay p hl le_rfl] at he
  rw [cut_pay h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma part_cost (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) (speed : ℝ) :
    Upright.cost speed p = Upright.cost speed (p.restrict p.first a) + Upright.cost speed (p.restrict a b) +
      Upright.cost speed (p.restrict b p.last) := by
  simp only [Upright.cost,History.duration,three_pay h hp ha hb hw]
  dsimp only [History.restrict]
  ring
lemma part_cost_split (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    Upright.cost v (p.restrict a c) = Upright.cost v (p.restrict a b) + Upright.cost v (p.restrict b c) := by
  have hq := (splice_restrict h hp ha hc hw).1.1
  have he := cut_pay h hq (show (p.restrict a c).On none b from ⟨hb,hab,hbc⟩)
  change Upright.pay (p.restrict a c) =
    Upright.pay ((p.restrict a c).restrict a b) + Upright.pay ((p.restrict a c).restrict b c) at he
  rw [nested_pay p le_rfl hbc,nested_pay p hab le_rfl] at he
  simp only [Upright.cost,he]
  dsimp only [History.duration,History.restrict]
  ring

lemma part_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : Upright.cost v (p.restrict a a) = 0 := by
  have he := part_cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

lemma part_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {m : ℕ}
    (hw : p.Within (f 0) (f m)) (v : ℝ) :
    (∑ j ∈ Finset.range m, Upright.cost v (p.restrict (f j) (f (j+1)))) =
      Upright.cost v (p.restrict (f 0) (f m)) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero,part_cost_zero h hp ⟨hl _,hw.1,hw.2.2⟩]
  | succ m ih =>
    have hm := hf (Nat.zero_le m)
    have hs := hf (Nat.le_succ m)
    rw [Finset.sum_range_succ,ih ⟨hw.1,hm,hs.trans hw.2.2⟩,
      part_cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]
lemma pay_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {n : ℕ}
    (h₀ : p.first = f 0) (hn : p.last = f n) (v : ℝ) :
    (∑ j ∈ Finset.range n, Upright.cost v (p.restrict (f j) (f (j+1)))) = Upright.cost v p := by
  have hw : p.Within (f 0) (f n) := ⟨h₀.le,hf (Nat.zero_le n),hn.ge⟩
  have ha : p.On none (f 0) := ⟨hl _,hw.1,hw.2.1.trans hw.2.2⟩
  have hb : p.On none (f n) := ⟨hl _,hw.1.trans hw.2.1,hw.2.2⟩
  rw [part_cost_sum h hp hf hl hw,part_cost h hp (hl _) (hl _) hw,h₀,hn,
    part_cost_zero h hp ha,part_cost_zero h hp hb,zero_add,add_zero]

end TetrominoDeposition.Sh.Upright.TiltedPanel
