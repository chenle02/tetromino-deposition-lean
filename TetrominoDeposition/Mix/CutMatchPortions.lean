/-
Le Chen. A part of the proof: `Exchange/MatchPortions` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchPortions
public import TetrominoDeposition.Mix.CutMatchFaces
public import TetrominoDeposition.Exchange.MatchFaces
public import TetrominoDeposition.Exchange.MatchConstants

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {Q N : Set (ℝ × Tag)}

/-- The portion of p in one strip, between its first and last added launch. The upper bound
hc on its cost is the one that `uses_all` gives. It nearly fills the strip and follows one
line i, at nearly full cost, and it is near the ends of the line at both faces. -/
theorem strip_use (hY : Cutting Y) (hp : p.Valid Y o) {S : Spans}
    {v a r d e s H D δ : ℝ} {k : ℕ} {l : Fin k → Datum} (hl : Single S v a r d e s H l N Y)
    (hA : Allowed D δ d l) (hr : 0 < r) (hd : 0 < d) (hB : 0 ≤ S.B r) (hH : 0 ≤ H+D+e)
    (hQ : ∀ q ∈ Q, Launch Y q.1 q.2) {t₀ t₁ : ℝ} (hN : ∀ q ∈ Q, q.1 = t₀ → q ∈ N)
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hu : Used Q p t₀)
    (ha : a ≤ t₀) (hb : t₁ ≤ a+d*r) (hz : t₁ < 0 ∨ 0 < t₀)
    (hc : (p.restrict (before t₀) (after t₁)).cost v ≤ (H-s)*S.B r) :
    t₀ ≤ a+e*r ∧ a+(d-e)*r ≤ t₁ ∧ ∃ i,
      (-s+(l i).2.2-e)*S.B r ≤ (p.restrict (before t₀) (after t₁)).cost v ∧
      |(p.site (before t₀):ℝ)/S.W r - (l i).1| ≤ (1+D)*e ∧
      |(p.site (after t₁):ℝ)/S.W r - (l i).2.1| ≤ (1+D)*e := by
  obtain ⟨-,h⟩ := strip_portion hY hp hl hA hB hH hQ hN h0 h1 h01 hu ha hb hz
  obtain ⟨g0,g1,i,hn,hi⟩ := h hc
  obtain ⟨f0,f1⟩ := face_sites hY hp h0 h1 h01 hr hd (hA.1 i).2.2.1 hn ha g0 hb g1
  exact ⟨g0,g1,i,hi,f0,f1⟩

end TetrominoDeposition.Mix.CutMatching
