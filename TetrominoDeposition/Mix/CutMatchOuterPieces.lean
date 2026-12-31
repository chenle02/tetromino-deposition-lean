/-
Le Chen. A part of the proof: `Exchange/MatchOuterPieces` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchOuterPieces
public import TetrominoDeposition.Mix.CutMatchCrossings
public import TetrominoDeposition.Mix.CutMatchOffsets
public import TetrominoDeposition.Exchange.MatchCrossings
public import TetrominoDeposition.Mix.CutMatchAssign
public import TetrominoDeposition.Exchange.MatchAssign

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

lemma hole_le {S : Spans} {r D h : ℝ} (z : Tag) (hh : 0 ≤ h*r) :
    (hole S r D h z : ℝ) ≤ h*r := by
  unfold hole
  split_ifs
  · rw [Real.coe_toNNReal _ hh]
  · simpa using hh

/-- At the times |t| ≥ 2r the changed and filled assignment (k,l) has the launches of k. -/
theorem outer_same {S : Spans} {r D h : ℝ} {Z Z' f : Copies} {pts : Bool → Set (ℝ × Tag)}
    (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hZ : ∀ k, RegularAxis (side k Z))
    (hZ' : ∀ k, RegularAxis (side k Z'))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f)))
    (ha : ∀ k t z, Launch (side k Z') t z ↔ Launch (side k Z) t z ∨ (t,z) ∈ pts k)
    (ho : ∀ k, ∀ q ∈ pts k, (hole S r D h q.2:ℝ) < |q.1|) (hp : ∀ k, ∀ q ∈ pts k, |q.1| < 2*r)
    (k l : Bool) {t : ℝ} (ht : 2*r ≤ |t|) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z' f) k l) t z ↔ Launch (side k Z) t z := by
  have b1 : ¬ |t| ≤ (hole S r D 1 z : ℝ) := by
    have := hole_le (S := S) (D := D) (h := 1) z (by linarith : 0 ≤ 1*r)
    linarith
  have b2 : ¬ |t| ≤ (hole S r D h z : ℝ) := by
    have h2 := hole_le (S := S) (D := D) z (mul_nonneg h0 hr.le)
    have h3 := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have hn : (t,z) ∉ seen S r D pts k l := by
    simp only [seen,mem_ofPred_eq,ite_eq_right b1]
    exact fun hq => (hp k _ hq).not_ge ht
  rw [assigned_adds hZ hZ' hf ha ho,or_iff_left hn,assigned_launch fun k => counted (hf k),
    ite_eq_right b1]
  have e : side k (fillAt (hole S r D h) Z f) = Cell.refill (hole S r D h) (side k Z)
      (side k (fillAt (hole S r D h) Z f)) := by
    rw [side_fill,refill_refill]
  rw [e,refill_launch (counted (hZ k)) (counted (hf k)),ite_eq_right b2]

/-- The offset of the prefix itself exceeds that of the suffix by at most τ. So `first_offset`
holds with the offset `lead`, at the price τ. -/
lemma lead_fore {S : Spans} {v r K τ : ℝ} {s : System} {q : Bool → History} {c : Bool → ℝ}
    (hB : 0 < S.B r) (h : Match.Witnesses s r (S.W r) (S.B r) K τ q c) (hA : s.Admissible) (κ : ℝ)
    (i : Bool) {x : ℝ} (hx : (q i).On none (before x)) :
    lead (S.B r) κ (classCost s v i)
        (((q i).restrict (q i).first (before x)).cost v - c i) ≤
      fore v (S.B r) κ (q i) x + τ := by
  rw [lead,div_le_iff₀ hB]
  have := (fore_cost (v := v) hB h hA κ i hx).2
  linarith

end TetrominoDeposition.Mix.CutMatching
