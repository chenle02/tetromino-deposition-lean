/-
Le Chen. Location of simultaneous output tests and of overlapping input boxes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.PackGrid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {N r B W C : ℝ} {X : AxisZ} {b : Rewards} {a a' : Centre}

private lemma pack_window {i : ℤ} {x w : ℝ} (hi : i ∈ siteWindow x w) :
    -w ≤ (i:ℝ)-x ∧ (i:ℝ)-x ≤ w :=
  abs_le.mp (show |(i:ℝ)-x| ≤ w from hi)

private lemma after_lag (h : AfterTest N r B W C a X b)
    (h' : AfterTest N r B W C a' X b) : a.1 - a'.1 ≤ 3*r := by
  obtain ⟨p,hp,hq⟩ := h.1
  apply le_of_not_gt
  intro ht
  exact h'.2.1 ⟨p,fun c hc => hp c (by linarith),fun j => (hq j).1⟩

lemma after_near (hr : 0 < r) (h : AfterTest N r B W C a X b)
    (h' : AfterTest N r B W C a' X b) :
    |a.1-a'.1| ≤ 3*r ∧ |a.2-a'.2| ≤ (C+4)*W := by
  have hl := after_lag h h'
  have hr' := after_lag h' h
  refine ⟨abs_sub_le_iff.mpr ⟨hl,hr'⟩,?_⟩
  obtain ⟨p,_,hp⟩ := h.1
  obtain ⟨c,hc,⟨ht,hv⟩,hz⟩ := h'.2.2 false _ (hp false).1
  have hi : time c ∈ Icc (a.1-8*r) (a.1+8*r) := ⟨by linarith,by linarith⟩
  obtain ⟨hx,hy⟩ := pack_window ((hp false).2 c hc hi)
  obtain ⟨hx',hy'⟩ := pack_window hz
  rw [abs_le]
  constructor <;> linarith

def Overlaps (r W : ℝ) (a a' : Centre) :=
  ∃ t k, InBox r W a t k ∧ InBox r W a' t k

lemma overlap_near (hC : 10 ≤ C) (hr : 0 < r) (hW : 2 ≤ W)
    (h : Overlaps r W a a') :
    |a.1-a'.1| ≤ 3*r ∧ |a.2-a'.2| ≤ (C+4)*W := by
  obtain ⟨t,k,⟨⟨ht,hu⟩,hx⟩,⟨⟨ht',hu'⟩,hy⟩⟩ := h
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · obtain ⟨hx₁,hx₂⟩ := pack_window hx
    obtain ⟨hy₁,hy₂⟩ := pack_window hy
    have hw := mul_le_mul_of_nonneg_right hC (show 0 ≤ W by linarith)
    rw [abs_le]
    constructor <;> linarith

end TetrominoDeposition.Shells.Count
