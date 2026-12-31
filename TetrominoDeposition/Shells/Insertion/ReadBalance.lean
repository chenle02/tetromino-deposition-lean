/-
Le Chen. S6 insertion. An exact increment identity on both sides of an arbitrary origin. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadReverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

variable {X : AxisZ} {t l r : ℝ}

private lemma read_balance (hx : RegularAxis X) (a : ℝ) (d : ℤ) (z : Tag) (ht : 0 ≤ t) :
    (Cell.recenter a d (axis X)).1 z t.toNNReal + forward X (d+z.1,z.2) a +
        reverseOpen X (d+z.1,z.2) (a+t) =
      forward X (d+z.1,z.2) (a+t) + reverseOpen X (d+z.1,z.2) a := by
  let w := (d+z.1,z.2)
  have hu : a ≤ a+t := le_add_of_nonneg_right ht
  have hp := forward_mono hx w hu
  have hn := reverseOpen_anti hx w hu
  simp only [Cell.recenter,add_comm z.1 d]
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left ha]
    have hi : (Cell.moveForward a.toNNReal (axis X)).1 w t.toNNReal =
        forward X w (a+t) - forward X w a := by
      rw [forward,Real.toNNReal_add ha ht]
      rfl
    have he : reverseOpen X w (a+t) = reverseOpen X w a := by
      simp only [reverseOpen,Real.toNNReal_of_nonpos (neg_nonpos.mpr (ha.trans hu)),
        Real.toNNReal_of_nonpos (neg_nonpos.mpr ha)]
    rw [hi,he,Nat.sub_add_cancel hp]
  · have ha' : a ≤ 0 := le_of_not_gt (fun h => ha h.le)
    have hz : forward X w a = 0 := by
      rw [forward,Real.toNNReal_of_nonpos ha']
      exact ((read_paths hx).1 w).1
    have hb : (-a).toNNReal - t.toNNReal = (-(a+t)).toNNReal := by
      rw [NNReal.sub_def,Real.coe_toNNReal _ (neg_nonneg.mpr ha'),Real.coe_toNNReal _ ht]
      congr 1
      abel
    have hc : t.toNNReal - (-a).toNNReal = (a+t).toNNReal := by
      rw [NNReal.sub_def,Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (neg_nonneg.mpr ha'),
        sub_neg_eq_add,add_comm]
    rw [ite_eq_right ha]
    change ((reverseOpen X w a - leftLim ((axis X).2 w) ((-a).toNNReal - t.toNNReal)) +
      (axis X).1 w (t.toNNReal - (-a).toNNReal)) + forward X w a + reverseOpen X w (a+t) = _
    rw [hb,hc,hz,add_zero]
    change reverseOpen X w a - reverseOpen X w (a+t) + forward X w (a+t) +
      reverseOpen X w (a+t) = forward X w (a+t) + reverseOpen X w a
    rw [add_comm (_ - _),add_assoc,Nat.sub_add_cancel hn]

lemma read_increase (hx : RegularAxis X) (a : ℝ) (d : ℤ) (z : Tag) (hl : 0 ≤ l) (hr : l ≤ r) :
    (Cell.recenter a d (axis X)).1 z l.toNNReal < (Cell.recenter a d (axis X)).1 z r.toNNReal ↔
    ∃ t ∈ Ioc l r, Launch X (a+t) (d+z.1,z.2) := by
  have h₁ := read_balance hx a d z hl
  have h₂ := read_balance hx a d z (hl.trans hr)
  have hu : a+l ≤ a+r := by linarith
  have hp := forward_mono hx (d+z.1,z.2) hu
  have hn := reverseOpen_anti hx (d+z.1,z.2) hu
  have h : (Cell.recenter a d (axis X)).1 z l.toNNReal <
      (Cell.recenter a d (axis X)).1 z r.toNNReal ↔
      forward X (d+z.1,z.2) (a+l) < forward X (d+z.1,z.2) (a+r) ∨
      reverseOpen X (d+z.1,z.2) (a+r) < reverseOpen X (d+z.1,z.2) (a+l) := by omega
  rw [h,forward_jump hx _ hu,reverseOpen_jump hx _ hu]
  constructor
  · rintro (⟨t,_,⟨ht,ht'⟩,hj⟩|⟨t,_,⟨ht,ht'⟩,hj⟩) <;>
      exact ⟨t-a,⟨by linarith,by linarith⟩,by rwa [show a+(t-a) = t by abel]⟩
  · rintro ⟨t,⟨ht,ht'⟩,hj⟩
    have hm : a+t ∈ Ioc (a+l) (a+r) := ⟨by linarith,by linarith⟩
    rcases lt_trichotomy (a+t) 0 with hh|hh|hh
    · exact .inr ⟨_,hh,hm,hj⟩
    · rw [hh] at hj
      have hs : 0 < (|(0:ℝ)|).toNNReal := hj.1
      simp at hs
    · exact .inl ⟨_,hh,hm,hj⟩

end TetrominoDeposition.Shells.Insertion
