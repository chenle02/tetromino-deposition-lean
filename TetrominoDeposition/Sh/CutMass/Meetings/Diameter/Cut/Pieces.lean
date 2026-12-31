/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: SpliceCut, SpliceSum, SplicePanels. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab splice_restrict spliceFace spliceFace_zero spliceFace_mono splicePanel splice_panels)

universe u

section

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma splice_pay_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a p.last) := by
  rw [← Anchor.pay_join,h.2.1 p none hp a ha]

lemma splice_nested_pay (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    pay ((p.restrict a b).restrict c d) = pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [pay,he]

lemma splice_pay (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a b) +
      pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := splice_pay_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change pay (p.restrict p.first b) =
    pay ((p.restrict p.first b).restrict p.first a) +
    pay ((p.restrict p.first b).restrict a b) at he
  rw [splice_nested_pay p le_rfl hab,splice_nested_pay p hl le_rfl] at he
  rw [splice_pay_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

end

section

variable {X : AxisZ} {p : History} {a b c : Layer}

lemma splice_cost_split (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hq := (splice_restrict h hp ha hc hw).1.1
  have he := splice_pay_cut h hq (show (p.restrict a c).On none b from ⟨hb,hab,hbc⟩)
  change pay (p.restrict a c) =
    pay ((p.restrict a c).restrict a b) + pay ((p.restrict a c).restrict b c) at he
  rw [splice_nested_pay p le_rfl hbc,splice_nested_pay p hab le_rfl] at he
  simp only [Refill.cost,he]
  dsimp only [History.duration,History.restrict]
  ring

lemma splice_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : cost v (p.restrict a a) = 0 := by
  have he := splice_cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

lemma splice_cost_sum (h : Cutting X) (hp : p.Valid X none)
    {f : ℕ → Layer} (hf : Monotone f) (hl : ∀ j, IsLayer none (f j)) {m : ℕ}
    (hw : p.Within (f 0) (f m)) (v : ℝ) :
    (∑ j ∈ Finset.range m, cost v (p.restrict (f j) (f (j+1)))) =
      cost v (p.restrict (f 0) (f m)) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero,splice_cost_zero h hp ⟨hl _,hw.1,hw.2.2⟩]
  | succ m ih =>
    have hm := hf (Nat.zero_le m)
    have hs := hf (Nat.le_succ m)
    rw [Finset.sum_range_succ,ih ⟨hw.1,hm,hs.trans hw.2.2⟩,
      splice_cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]

end

section

variable {X : AxisZ} {p : History} {a t : ℝ} {m j : ℕ}

lemma paid_panels (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (v : ℝ) :
    (∀ j < m, panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, cost v (splicePanel p a t j)) =
      cost v (p.restrict (before a) (before (a+m*t))) := by
  obtain ⟨h₁,h₂,_⟩ := splice_panels h hp ht hw v
  refine ⟨h₁,h₂,?_⟩
  have hf : p.Within (spliceFace a t 0) (spliceFace a t m) := by
    rw [spliceFace_zero]
    exact hw
  have he := splice_cost_sum h hp (spliceFace_mono a ht) (fun j => .inl rfl) hf v
  rw [spliceFace_zero] at he
  exact he

end

end TetrominoDeposition.Sh.Ramp.Cut
