/-
Le Chen. A part of the proof: `Exchange/MatchStrip` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Mix.CutMatchBase
public import TetrominoDeposition.Exchange.MatchStrip
public import TetrominoDeposition.Exchange.MatchFour
public import TetrominoDeposition.Exchange.OptionsMiddle
public import TetrominoDeposition.Shells.LinesTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {Q N : Set (ℝ × Tag)}

/-- The two uses of `Single` for the portion between two used launches of one strip, on
one side of the cut. It costs at least -s-D-e, and if it costs at most -s+H, it follows
one line through the strip at nearly full cost. -/
theorem strip_portion (hY : Cutting Y) (hp : p.Valid Y o) {S : Spans}
    {v a r d e s H D δ : ℝ} {k : ℕ} {l : Fin k → Datum} (hl : Single S v a r d e s H l N Y)
    (hA : Allowed D δ d l) (hB : 0 ≤ S.B r) (hH : 0 ≤ H+D+e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) {t₀ t₁ : ℝ} (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N)
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hu : Used Q p t₀)
    (ha : a ≤ t₀) (hb : t₁ ≤ a+d*r) (hz : t₁ < 0 ∨ 0 < t₀) :
    let q := p.restrict (before t₀) (after t₁)
    (-(D+e)-s)*S.B r ≤ q.cost v ∧ (q.cost v ≤ (H-s)*S.B r →
      t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧
        ∃ i, Near S a r d e (l i) q ∧ (-s+(l i).2.2-e)*S.B r ≤ q.cost v) := by
  intro q
  have hle : before t₀ ≤ after t₁ := (before_after t₀).le.trans (Interior.cyl_after h01)
  have hq := outer_ordinary (cut_endpoints hY hp h0 h1 hle).1
    (hz.imp (fun h => (after_le_before.mpr h).trans le_rfl)
      fun h => (after_le_before.mpr h).trans le_rfl)
  have h3 : q.cost v ≤ (H-s)*S.B r → t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧
      ∃ i, Near S a r d e (l i) q ∧ (-s+(l i).2.2-e)*S.B r ≤ q.cost v := fun h =>
    hl q hq.1 (Interior.cyl_before ha) (Interior.cyl_after hb)
      (uses_of_used hY hp h0 h1 h01 hQ hN hu) (by rwa [neg_add_eq_sub])
  refine ⟨?_,h3⟩
  rcases le_total (q.cost v) ((H-s)*S.B r) with h | h
  · obtain ⟨_,_,i,_,h4⟩ := h3 h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hB) h4
    linarith [(abs_le.mp (hA.1 i).2.2.2).1]
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hB) h

end TetrominoDeposition.Mix.CutMatching
