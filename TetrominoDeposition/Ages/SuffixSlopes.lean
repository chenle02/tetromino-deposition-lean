/-
Le Chen. Countable tests for the two centred scores on a common suffix. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SuffixExcess
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {p r e u : ℝ} {y : ℤ}

lemma suffix_score_rational (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hp : 0 ≤ p) (hpe : p ≤ e) {g : ℝ → ℝ} (hg : Continuous g)
    (h : g p < X.score (e-p) p u y ω) :
    ∃ t : ℚ, (t : ℝ) ∈ Icc 0 p ∧ g t < X.score (e-t) t u y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd (e-p) p u y
  obtain ⟨t,ht,_,hb,hlt⟩ := hw.rational hn hp hpe hg h
  exact ⟨t,ht,hlt.trans_le (hb.le_score hn hd)⟩

lemma suffix_score_grid (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) (u : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, g p < X.score (e-p) p u y ω) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, g p < X.score (e-p) p u y ω := by
  apply suffixGrid_iff hr
  rintro p hp ⟨y,hy,h⟩
  obtain ⟨t,ht,hs⟩ := suffix_score_rational hn hd hp.1 (hp.2.trans hre) hg h
  exact ⟨t,ht,y,hy,hs⟩

/-- Both signs use the same grids and the same central speed v. -/
lemma suffix_slopes_grid (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) (u v l ξ z : ℝ) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, z < X.score (e-p) p (u+l) y ω - p*v - l*ξ*p ∨
      z < X.score (e-p) p (u-l) y ω - p*v + l*ξ*p) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, z < X.score (e-p) p (u+l) y ω - p*v - l*ξ*p ∨
      z < X.score (e-p) p (u-l) y ω - p*v + l*ξ*p := by
  apply suffixGrid_iff hr
  rintro p hp ⟨y,hy,h | h⟩
  · have hc : Continuous (fun t : ℝ => z + t*v + l*ξ*t) := by fun_prop
    obtain ⟨t,ht,hs⟩ := suffix_score_rational (u := u+l) (y := y) hn hd hp.1
      (hp.2.trans hre) hc (by linarith only [h])
    exact ⟨t,ht,y,hy,.inl (by linarith only [hs])⟩
  · have hc : Continuous (fun t : ℝ => z + t*v - l*ξ*t) := by fun_prop
    obtain ⟨t,ht,hs⟩ := suffix_score_rational (u := u-l) (y := y) hn hd hp.1
      (hp.2.trans hre) hc (by linarith only [h])
    exact ⟨t,ht,y,hy,.inr (by linarith only [hs])⟩

end Diagram

end TetrominoDeposition.Ages
