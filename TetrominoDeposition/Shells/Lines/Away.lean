/-
Le Chen. A part between two used launches that leaves the tube of a line has a site far
from its end, when the end is near the line and the part is short. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Whole
public import TetrominoDeposition.Shells.Count.ExcStep

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_restrict)
open Variables (Scales)

variable {S : Scales} {a s r d t g D ρ ψ : ℝ} {K : ℕ} {l : Datum} {Y : AxisZ}
  {p : History} {w w' : ℝ × Tag}

/-- ρ bounds the distance of the end from the line, ψ the duration of the part, in the
units W_r and r. The one site lost is the step at the first launch. -/
theorem leaves_far (cut : Cutting Y) (hp : p.Valid Y none) (hr : 0 < r) (hW : 0 < S.W r)
    (hd : 0 < d) (hs : s = r*t) (hz : |l.2.1-l.1| ≤ D*d) (hD : 0 ≤ D)
    (hf : p.first ≤ before w.1) (hl : before w'.1 ≤ p.last) (hww : w.1 < w'.1)
    (hψ : w'.1-w.1 ≤ ψ*r)
    (hend : |(p.site (before w'.1):ℝ)/S.W r-l.at d ((w'.1-a)/r)| ≤ ρ)
    {b : Layer} (hb : IsLayer none b) (h₀ : before w.1 ≤ b) (h₁ : b ≤ before w'.1) {m : ℕ}
    (h₂ : before (a+m*s) ≤ b) (h₃ : b ≤ before (a+m*s+s)) (ho : p.site b ∉ tube (S.W r) g d t l m) :
    ∃ c, (p.restrict (after w.1) (before w'.1)).On none c ∧
      (g-D*t-ρ-D*ψ)*S.W r-1 ≤
        |((p.restrict (after w.1) (before w'.1)).site c:ℝ)-
          (p.restrict (after w.1) (before w'.1)).finish| := by
  have haw : after w.1 ≤ before w'.1 := after_le_before hww
  have hba := (splice_before_lt_after w.1).le
  have hw : p.Within (after w.1) (before w'.1) := ⟨hf.trans hba,haw,hl⟩
  obtain ⟨hq,-,hq₂⟩ := splice_restrict cut hp (.inr (.inl rfl)) (.inl rfl) hw
  have hsite := (cut.1 p none hp _ _ (.inr (.inl rfl)) (.inl rfl) hw).2
  have t₀ := Interior.time_mono h₀
  have t₁ := Interior.time_mono h₁
  have t₂ := Interior.time_mono h₂
  have t₃ := Interior.time_mono h₃
  change w.1 ≤ time b at t₀
  change time b ≤ w'.1 at t₁
  change a+m*s ≤ time b at t₂
  change time b ≤ a+m*s+s at t₃
  rw [hs] at t₂ t₃
  have hoff := off_tube hW hd hz hD (u := (time b-a)/r) (by rw [le_div_iff₀ hr]; linarith)
    (by rw [div_le_iff₀ hr]; linarith) ho
  have hmove : |l.at d ((time b-a)/r)-l.at d ((w'.1-a)/r)| ≤ D*ψ := by
    refine (at_move hd hz _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hfar : (g-D*t-ρ-D*ψ)*S.W r ≤ |(p.site b:ℝ)-p.site (before w'.1)| := by
    have h₄ := abs_sub_le ((p.site b:ℝ)/S.W r) ((p.site (before w'.1):ℝ)/S.W r)
      (l.at d ((time b-a)/r))
    have h₅ := abs_sub_le ((p.site (before w'.1):ℝ)/S.W r) (l.at d ((w'.1-a)/r))
      (l.at d ((time b-a)/r))
    rw [abs_sub_comm (l.at d ((w'.1-a)/r))] at h₅
    have h₆ : g-D*t-ρ-D*ψ ≤ |(p.site b:ℝ)/S.W r-(p.site (before w'.1):ℝ)/S.W r| := by linarith
    rwa [← sub_div,abs_div,abs_of_pos hW,le_div_iff₀ hW] at h₆
  rw [hq₂]
  rcases le_or_gt (after w.1) b with h | h
  · refine ⟨b,⟨hb,h,h₁⟩,?_⟩
    rw [hsite b ⟨h,h₁⟩]
    linarith
  · -- then b is the layer just before the first launch
    have hbt : time b = w.1 :=
      le_antisymm (Interior.time_mono h.le) t₀
    have he : b = before w.1 := by
      rcases hb with hb | hb | hb
      · rw [hb,hbt]
      · rw [hb,hbt] at h
        exact (lt_irrefl _ h).elim
      · exact (hb.1 rfl).elim
    refine ⟨after w.1,⟨.inr (.inl rfl),le_rfl,haw⟩,?_⟩
    rw [hsite _ ⟨le_rfl,haw⟩]
    have h₄ := Count.Exc.step cut hp hf (haw.trans hl)
    rw [he] at hfar
    have h₅ := abs_sub_le (p.site (before w.1):ℝ) (p.site (after w.1)) (p.site (before w'.1))
    rw [abs_sub_comm (p.site (before w.1):ℝ) (p.site (after w.1))] at h₅
    linarith

end TetrominoDeposition.Shells.Lines
