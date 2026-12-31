/-
Le Chen. IV.3. Book, Chapter 20. Adapted for upright payment from Shells/Diameter
(SpliceCut, SpliceJoin, SpliceSum, SplicePanels, Splice).
-/
module

public import TetrominoDeposition.Shells.Diameter.Proof
public import TetrominoDeposition.Sh.UprightDiameter.Offers
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced.Core

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Diameter hiding Hits WideAt Wide Ordinary Gain ConfinedGain Bins Uniform

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma splice_reward (h : Cutting X) (hp : p.Valid X none)
    (_ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a b) +
      pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := Trace.Meet.pay_split hq a
  change pay (p.restrict p.first b) =
    pay ((p.restrict p.first b).restrict p.first a) +
    pay ((p.restrict p.first b).restrict a b) at he
  rw [Trace.Meet.pay_nested p le_rfl hab,Trace.Meet.pay_nested p hl le_rfl] at he
  rw [Trace.Meet.pay_split hp b,he]

variable {X : AxisZ} {p q r : History} {u a b v : Layer}

lemma splice_join (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hpq : p.finish = q.start) (hqr : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      pay w = pay p + pay q + pay r := by
  obtain ⟨he,hf⟩ := splice_two h hp hq hpq
  obtain ⟨hw,hg⟩ := splice_two h he hr (hf.trans hqr)
  exact ⟨_,hw,rfl,hg,by rw [Trace.Meet.pay_join,Trace.Meet.pay_join]⟩

variable {X : AxisZ} {p : History} {a b c : Layer}

lemma splice_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : cost v (p.restrict a a) = 0 := by
  have he := Trace.Meet.cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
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
      Trace.Meet.cost_split h hp (hl 0) (hl m) (hl (m+1)) hw hm hs]
variable {X : AxisZ} {p : History} {a t : ℝ} {m j : ℕ}

lemma splice_panels (h : Cutting X) (hp : p.Valid X none) (ht : 0 ≤ t)
    (hw : p.Within (before a) (before (a+m*t))) (v : ℝ) :
    (∀ j < m, Diameter.panel (a+j*t) t X (splicePanel p a t j)) ∧
    (∀ j, j+1 < m → (splicePanel p a t j).finish = (splicePanel p a t (j+1)).start) ∧
    (∑ j ∈ Finset.range m, cost v (splicePanel p a t j)) =
      cost v (p.restrict (before a) (before (a+m*t))) := by
  refine ⟨fun j hj => ?_,fun j hj => ?_,?_⟩
  · have he := (splice_restrict h hp (.inl rfl) (.inl rfl) (splicePanel_within ht hw hj)).1
    have he' : spliceFace a t (j+1) = before (a+j*t+t) := by
      unfold spliceFace
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
    unfold Diameter.panel
    rw [← he']
    exact he
  · exact splicePanel_end h hp ht hw (Nat.lt_of_succ_lt hj)
  · have hf : p.Within (spliceFace a t 0) (spliceFace a t m) := by
      rw [spliceFace_zero]
      exact hw
    have he := splice_cost_sum h hp (spliceFace_mono a ht) (fun j => .inl rfl) hf v
    rw [spliceFace_zero] at he
    exact he
section

/-- The same whole-pair offer survives, even when the set of
competitors does not have an attained maximum. -/
lemma splice_offer {X Y : AxisZ} {a T t s : ℝ} {z : Cell.Tag} {f : Price} {p : History}
    (h : Cutting X) (h' : Cutting Y) (hquiet : ∀ u, ¬ Launch X t u)
    (hnew : ∀ r u, Launch Y r u ↔ Launch X r u ∨ (r = t ∧ u = z))
    (hp : Offered (slab a T X) f p s) :
    ∃ q r, Offered (slab a T Y) f q r ∧ s ≤ r := by
  obtain ⟨hp,r,hr,rfl⟩ := hp
  obtain ⟨q,hq,hi,hj,hs,_⟩ := Trace.stay_insert h h' hquiet hnew hp
  exact ⟨q,_,⟨hq,r,by rwa [hi,hj],rfl⟩,add_le_add le_rfl hs⟩

end

end TetrominoDeposition.Sh.Upright.Priced.Core
