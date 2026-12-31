/-
Le Chen. The change of X10 has the form that `output_outside` asks for: the added
launches lie beyond the times of I_r, inside the hole of time 2r, and inputs that agree off
I_r get the same ones. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Outside
public import TetrominoDeposition.Exchange.MatchTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Horizon Tag)
open Match (hole SameStrips Adds)

variable {S : Scales} {r D h : ℝ}

/-- Times beyond hr are off the hole I_r at every site. -/
lemma off_hole {t : ℝ} (ht : 0 < |t|) (h1 : h*r < |t|) (j : Tag) : Off (hole S r D h) t j := by
  unfold Off hole
  split_ifs
  · exact (Real.toNNReal_lt_toNNReal_iff ht).2 h1
  · exact Real.toNNReal_pos.2 ht

/-- Agreement off I_r gives agreement on the strips. -/
lemma strips_same (hr : 0 < r) (hh : h < 1/2) {X Y : Clock × Clock}
    (hs : SameOutside (hole S r D h) (values X) (values Y)) : SameStrips r X Y := by
  intro k t h1 h2 j
  exact same_iff.1 hs k t j (off_hole (by linarith) (by nlinarith) j)

variable {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
  {c : Clock × Clock → R → Clock × Clock}

/-- The change of X at the randomness a. -/
lemma adds_added (hr : 0 < r) (hh : h < 1/2) (hD : 0 ≤ S.W r) (H : Adds S r D pts c)
    (X : Clock × Clock) (a : R) :
    Added (hole S r D h) (hole S r D 2) (pts X a) X (c X a) where
  adds k t j := H.adds X a k t j
  far k q hq j := by
    have := (H.inside X a k).2 q hq
    exact off_hole (by linarith) (by nlinarith) j
  near k q hq := by
    obtain ⟨h1, h2, h3⟩ := (H.inside X a k).2 q hq
    have h4 : |(q.2.1:ℝ)| ≤ D * S.W r := by nlinarith
    unfold Off hole
    rw [ite_eq_left h4]
    exact not_lt.2 (Real.toNNReal_le_toNNReal h2.le)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs}

/-- Inputs with the same fillings of I_r have outputs with the same fillings of I_r. -/
theorem change_outside (hC : Translates C) (op : Operations C A G swap fill) (hr : 0 < r)
    (hh : h < 1/2) (hD : 0 ≤ S.W r) (H : Adds S r D pts c) {z z' : Pairs}
    (hf : ∀ v, fill (hole S r D h) z v = fill (hole S r D h) z' v) (a : R) :
    ∀ v, fill (hole S r D h) (output hC A fill (hole S r D 2) c (z,a)) v =
      fill (hole S r D h) (output hC A fill (hole S r D 2) c (z',a)) v := by
  rcases (op.outside _ z z').1 hf with rfl | ⟨-, -, he, hs⟩
  · exact fun _ => rfl
  have e : pts (lens hC A z.1 z.2) a = pts (lens hC A z'.1 z'.2) a :=
    H.reads _ _ (strips_same hr hh hs) a
  have h2 := adds_added hr hh hD H (lens hC A z'.1 z'.2) a
  rw [← e] at h2
  exact output_outside hC op (adds_added hr hh hD H (lens hC A z.1 z.2) a) h2 hf

end TetrominoDeposition.Exchange.Radii
