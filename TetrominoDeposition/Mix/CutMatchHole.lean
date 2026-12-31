/-
Le Chen. A part of the proof: `Exchange/MatchHole` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchHole
public import TetrominoDeposition.Mix.CutMatchAssign
public import TetrominoDeposition.Exchange.MatchAssign
public import TetrominoDeposition.Mix.CutMatchFaces
public import TetrominoDeposition.Exchange.MatchFaces

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

variable {S : Spans} {r D h : ℝ} {Z f : Copies}

/-- An assignment with k = l is that copy. -/
lemma assigned_self (k : Bool) : assigned S r D Z k k = side k Z := by simp [assigned]

/-- The launches at hr ≤ |t| ≤ r and |x| ≤ D W_r are those of the original l. At |t| = hr the
filling is read, but neither the filled nor the original clocks have a launch there. -/
theorem hole_agrees (hZ : ∀ k, RegularAxis (side k Z))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f))) (hr : 0 ≤ r) (hh : 0 ≤ h)
    {l : Bool}
    (n : ∀ z : Tag, ¬ Launch (side l Z) (-(h*r)) z ∧ ¬ Launch (side l Z) (h*r) z)
    (n' : ∀ z : Tag, ¬ Launch (side l (fillAt (hole S r D h) Z f)) (-(h*r)) z ∧
      ¬ Launch (side l (fillAt (hole S r D h) Z f)) (h*r) z)
    (k : Bool) {t : ℝ} {z : Tag} (h1 : h*r ≤ |t|) (h2 : |t| ≤ r)
    (hz : |(z.1:ℝ)| ≤ D * S.W r) :
    Launch (assigned S r D (fillAt (hole S r D h) Z f) k l) t z ↔ Launch (side l Z) t z := by
  have e1 : |t| ≤ (hole S r D 1 z : ℝ) := by
    simpa [hole,hz,Real.coe_toNNReal _ hr] using h2
  rw [assigned_launch (fun k => counted (hf k)),ite_eq_left e1]
  rcases h1.eq_or_lt with h3 | h3
  · rcases abs_choice t with h4 | h4
    · have e : t = h*r := by rw [h3,h4]
      rw [e]
      exact iff_of_false (n' z).2 (n z).2
    · have e : t = -(h*r) := by rw [h3,h4,neg_neg]
      rw [e]
      exact iff_of_false (n' z).1 (n z).1
  · have e : side l (fillAt (hole S r D h) Z f) = Cell.refill (hole S r D h) (side l Z)
        (side l (fillAt (hole S r D h) Z f)) := by
      rw [side_fill,refill_refill]
    have e2 : ¬ |t| ≤ (hole S r D h z : ℝ) := by
      simp only [hole,hz,ite_true,Real.coe_toNNReal',not_le,max_lt_iff]
      exact ⟨h3,(mul_nonneg hh hr).trans_lt h3⟩
    rw [e,refill_launch (counted (hZ l)) (counted (hf l)),ite_eq_right e2]

end TetrominoDeposition.Mix.CutMatching
