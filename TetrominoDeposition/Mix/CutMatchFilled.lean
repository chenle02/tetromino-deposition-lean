/-
Le Chen. A part of the proof: `Exchange/MatchFilled` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchFilled
public import TetrominoDeposition.Mix.CutMatchOuterPieces
public import TetrominoDeposition.Exchange.MatchOuterPieces
public import TetrominoDeposition.Mix.CutMatchChangesTarget
public import TetrominoDeposition.Exchange.MatchChangesTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables Shells.Lines

variable {S : Spans} {v a r d e s H D h : ℝ} {X Y : AxisZ}

/-- At the times |t| > hr a filled assignment has the launches of the assignment itself. -/
theorem filled_launch {Z f : Copies} (hr : 0 ≤ h*r) (hZ : ∀ k, Counted (side k Z))
    (hf : ∀ k, Counted (side k (fillAt (hole S r D h) Z f))) (k l : Bool) {t : ℝ}
    (ht : h*r < |t|) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z f) k l) t z ↔
      Launch (assigned S r D Z k l) t z := by
  have b : ¬ |t| ≤ (hole S r D h z : ℝ) := by
    have := hole_le (S := S) (D := D) z hr
    linarith
  have hs : ∀ m, Launch (side m (fillAt (hole S r D h) Z f)) t z ↔ Launch (side m Z) t z := by
    intro m
    have e : side m (fillAt (hole S r D h) Z f) = Cell.refill (hole S r D h) (side m Z)
        (side m (fillAt (hole S r D h) Z f)) := by
      rw [side_fill,refill_refill]
    rw [e,refill_launch (hZ m) (hf m),ite_eq_right b]
  rw [assigned_launch hf,assigned_launch hZ,hs,hs]

/-- `Follows` reads only the launches at the times of the strip. -/
theorem follows_congr {l : Datum}
    (he : ∀ t, a ≤ t → t ≤ a+d*r → ∀ z, (Launch X t z ↔ Launch Y t z))
    (hX : Follows S v a r d e s l X) : Follows S v a r d e s l Y := by
  obtain ⟨p,hp,h1,h2,h3,h4⟩ := hX
  refine ⟨p,persist hp fun t ha hb _ => he t (Windows.before_iff.mp ha) ?_ _,h1,h2,h3,h4⟩
  exact (PassageAgreement.after_le_before.mp hb).le

/-- `Single` reads only the launches at the times of the strip. -/
theorem single_congr {k : ℕ} {l : Fin k → Datum} {N : Set (ℝ × Tag)}
    (he : ∀ t, a ≤ t → t ≤ a+d*r → ∀ z, (Launch X t z ↔ Launch Y t z))
    (hX : Single S v a r d e s H l N X) : Single S v a r d e s H l N Y := by
  intro p hp h1 h2
  refine hX p (persist (Y := X) ⟨hp,rfl,rfl⟩ fun t ha hb _ => (he t ?_ ?_ _).symm).1 h1 h2
  · exact Windows.before_iff.mp (h1.trans ha)
  · have := hb.trans h2
    rw [after,after,Prod.Lex.toLex_le_toLex] at this
    rcases this with h | h
    exacts [le_of_lt h,h.1.le]

/-- The output of `EightChanges` for one assignment and strip, in the filled clocks. -/
theorem strip_filled {Z f : Copies} (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h < 1/2)
    (hZ : ∀ k, Counted (side k Z))
    (hf : ∀ k, Counted (side k (fillAt (hole S r D h) Z f))) (k k' : Bool) (i : Fin 4) :
    (∀ l : Datum, Follows S v (stripStart r i) r (stripSpan i) e s l (assigned S r D Z k k') →
      Follows S v (stripStart r i) r (stripSpan i) e s l
        (assigned S r D (fillAt (hole S r D h) Z f) k k')) ∧
    ∀ (m : ℕ) (l : Fin m → Datum) (N : Set (ℝ × Tag)),
      Single S v (stripStart r i) r (stripSpan i) e s H l N (assigned S r D Z k k') →
      Single S v (stripStart r i) r (stripSpan i) e s H l N
        (assigned S r D (fillAt (hole S r D h) Z f) k k') := by
  have he : ∀ t, stripStart r i ≤ t → t ≤ stripStart r i+stripSpan i*r → ∀ z,
      (Launch (assigned S r D Z k k') t z ↔
        Launch (assigned S r D (fillAt (hole S r D h) Z f) k k') t z) := by
    intro t ha hb z
    refine (filled_launch (mul_nonneg h0 hr.le) hZ hf k k' ?_ z).symm
    have := strip_far hr i ha hb
    nlinarith
  exact ⟨fun l => follows_congr he,fun m l N => single_congr he⟩

end TetrominoDeposition.Mix.CutMatching
