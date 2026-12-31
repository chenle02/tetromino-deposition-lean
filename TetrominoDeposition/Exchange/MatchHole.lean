/-
Le Chen. Between the small hole I_r and the time distance r every assignment (k,l) of
every admitted filling has the clocks of the original l. And the distances of a path to the
witnesses at the faces, from those to the lines. Book, Chapter 16, "Returning to the original
inner clocks".
-/
module

public import TetrominoDeposition.Exchange.MatchAssign
public import TetrominoDeposition.Exchange.MatchFaces

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

variable {S : Scales} {r D h : ℝ} {Z f : Copies}

/-- An assignment with k = l is that copy. -/
lemma assigned_self (k : Bool) : assigned S r D Z k k = side k Z := by simp [assigned]

/-- The launches at hr ≤ |t| ≤ r and |x| ≤ D W_r are those of the original l. At |t| = hr the
filling is read, but neither the filled nor the original clocks have a launch there. -/
theorem hole_agrees (hZ : ∀ k, RegularAxis (side k Z))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f))) (hr : 0 ≤ r) (hh : 0 ≤ h) {l : Bool}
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

/-- A path within f of the end c of a line, in units W, is within f W of the site that
defines this end, and its site is at most (C+f) W if |c| ≤ C. -/
lemma face_witness {x y : ℤ} {W c C f : ℝ} (hW : 0 < W) (h : |(x:ℝ)/W - c| ≤ f)
    (hc : c = y/W) (hC : |c| ≤ C) : |(x:ℝ) - y| ≤ f*W ∧ |(x:ℝ)| ≤ (C+f)*W := by
  have h1 : |(x:ℝ)/W| ≤ C+f := by
    have := abs_sub_abs_le_abs_sub ((x:ℝ)/W) c
    linarith
  rw [abs_div,abs_of_pos hW,div_le_iff₀ hW] at h1
  refine ⟨?_,h1⟩
  rwa [hc,← sub_div,abs_div,abs_of_pos hW,div_le_iff₀ hW] at h

end TetrominoDeposition.Exchange.Match
