/-
Le Chen. A part of the proof: `Exchange/MatchFaces` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchFaces
public import TetrominoDeposition.Mix.CutMatchStrip
public import TetrominoDeposition.Exchange.MatchStrip
public import TetrominoDeposition.Mix.CutMatchLayers
public import TetrominoDeposition.Exchange.MatchLayers

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {S : Spans}

/-- The sites of p at the two ends of a portion that nearly fills the strip [a,a+dr] near the
line l are within (1+D)e of the ends of l. -/
theorem face_sites (hY : Cutting Y) (hp : p.Valid Y o) {a r d e D t₀ t₁ : ℝ} {l : Datum}
    (h0 : p.On o (before t₀)) (h1 : p.On o (after t₁)) (h01 : t₀ ≤ t₁) (hr : 0 < r) (hd : 0 < d)
    (hl : |l.2.1-l.1| ≤ D*d) (hn : Near S a r d e l (p.restrict (before t₀) (after t₁)))
    (ha : a ≤ t₀) (ha' : t₀ ≤ a+e*r) (hb : t₁ ≤ a+d*r) (hb' : a+(d-e)*r ≤ t₁) :
    |(p.site (before t₀):ℝ)/S.W r - l.1| ≤ (1+D)*e ∧
      |(p.site (after t₁):ℝ)/S.W r - l.2.1| ≤ (1+D)*e := by
  have hab : before t₀ ≤ after t₁ := (before_after t₀).le.trans (Interior.cyl_after h01)
  have hf : (p.restrict (before t₀) (after t₁)).first = before t₀ := rfl
  have hg : (p.restrict (before t₀) (after t₁)).last = after t₁ := rfl
  have e0 : l.at d 0 = l.1 := by simp [Datum.at]
  have e1 : l.at d d = l.2.1 := by simp [Datum.at,hd.ne']
  constructor
  · have h := near_face (x := 0) hn hd hl (b := before t₀)
      ⟨.inl rfl,hf.le,hab.trans hg.ge⟩ (by
        change |(t₀-a)/r - 0| ≤ e
        rw [sub_zero,abs_of_nonneg (div_nonneg (by linarith) hr.le),div_le_iff₀ hr]
        linarith)
    rwa [e0,cut_site hY hp h0 h1 ⟨le_rfl,hab⟩] at h
  · have h := near_face (x := d) hn hd hl (b := after t₁)
      ⟨.inr (.inl rfl),hf.le.trans hab,hg.ge⟩ (by
        change |(t₁-a)/r - d| ≤ e
        have g1 : (t₁-a)/r ≤ d := (div_le_iff₀ hr).mpr (by linarith)
        have g2 : d - e ≤ (t₁-a)/r := (le_div_iff₀ hr).mpr (by linarith)
        rw [abs_le]
        constructor <;> linarith)
    rwa [e1,cut_site hY hp h0 h1 ⟨hab,le_rfl⟩] at h

end TetrominoDeposition.Mix.CutMatching
