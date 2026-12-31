/-
Le Chen. Where a path of large saving stands at the faces of a strip, and why the strips
on both sides of -1 follow lines of the same index. Book, Chapter 16, "each removed portion
follows one prescribed line within e" and "The first two removed portions therefore use the
same index".
-/
module

public import TetrominoDeposition.Exchange.MatchStrip
public import TetrominoDeposition.Exchange.MatchLayers

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Shells.Lines

variable {Y : AxisZ} {o : ZeroOption} {p : History} {S : Scales}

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

/-- The portions on both sides of a face shared by two strips follow lines of the same
index, if the ends of the lines there are separated and the short join moves little. -/
theorem same_line {k : ℕ} {l l' : Fin k → Datum} {i j : Fin k} {x x' W f ε δ : ℝ} (hW : 0 < W)
    (hs : ∀ i j, i < j → (l i).2.1 + δ ≤ (l j).2.1) (he : ∀ i, (l' i).1 = (l i).2.1)
    (h1 : |x/W - (l i).2.1| ≤ f) (h2 : |x'/W - (l' j).1| ≤ f) (hj : |x' - x| ≤ ε*W)
    (hδ : 2*f + ε < δ) : i = j := by
  refine same_index (y := fun i => (l i).2.1) hs h1 (he j ▸ h2) ?_ hδ
  rw [← sub_div,abs_div,abs_of_pos hW,div_le_iff₀ hW,abs_sub_comm]
  exact hj

/-- The site of the witness that the line starts or ends at, in units W: both are rounded to
within one lattice step, so the path is within f + 1/W of the witness. -/
lemma witness_near {x y W c f : ℝ} (hW : 0 < W) (h1 : |x/W - c| ≤ f) (h2 : |y - W*c| ≤ 1) :
    |y - x| ≤ (f + 1/W)*W := by
  have e1 : |x - W*c| ≤ f*W := by
    have : x - W*c = (x/W - c)*W := by field_simp
    rw [this,abs_mul,abs_of_pos hW]
    exact mul_le_mul_of_nonneg_right h1 hW.le
  have e2 : (f+1/W)*W = f*W + 1 := by field_simp
  rw [e2]
  have h3 := abs_sub_le y (W*c) x
  rw [abs_sub_comm (W*c) x] at h3
  linarith

end TetrominoDeposition.Exchange.Match
