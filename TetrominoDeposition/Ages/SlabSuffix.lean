/-
Le Chen. Extending a suffix by an incoming winner and testing both tilts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a p r e u q : ℝ} {x y : ℤ}

lemma HasScore.prepend (h : X.HasScore (a+p) r u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    X.score a p u x ω + q ≤ X.score a (p+r) u y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd a p u x
  obtain ⟨_,hQ,hle⟩ := hw.join h hn ha hp hr
  exact hle.trans (hQ.le_score hn hd)

lemma score_cut (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hr : 0 ≤ r) (u : ℝ) (y : ℤ) :
    ∃ x q, X.HasScore (a+p) r u x y ω q ∧
      X.score a p u x ω + q = X.score a (p+r) u y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd a (p+r) u y
  obtain ⟨x,b,q,hb,hq,he⟩ := hw.cut hn ha hp hr
  exact ⟨x,q,hq,le_antisymm (hq.prepend hn hd ha hp hr)
    (he.le.trans (add_le_add (hb.le_score hn hd) le_rfl))⟩

/-- Both suffixes end at the same sticky time e. -/
lemma HasScore.extend_suffix (h : X.HasScore (e-p) p u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hp : 0 ≤ p) (hpr : p ≤ r) (hre : r ≤ e) :
    X.score (e-r) (r-p) u x ω + q ≤ X.score (e-r) r u y ω := by
  have hs : X.HasScore (e-r+(r-p)) p u x y ω q := by
    rwa [show e-r+(r-p) = e-p by ring]
  simpa only [sub_add_cancel] using
    hs.prepend hn hd (sub_nonneg.mpr hre) (sub_nonneg.mpr hpr) hp

lemma HasScore.split_suffix (h : X.HasScore (e-r) r u x y ω q)
    (hn : good (X.N ω)) (hp : 0 ≤ p) (hpr : p ≤ r) (hre : r ≤ e) :
    ∃ z b c, X.HasScore (e-r) (r-p) u x z ω b ∧ X.HasScore (e-p) p u z y ω c ∧ q = b+c := by
  have hs : X.HasScore (e-r) (r-p+p) u x y ω q := by rwa [sub_add_cancel]
  simpa only [show e-r+(r-p) = e-p by ring] using
    hs.cut hn (sub_nonneg.mpr hre) (sub_nonneg.mpr hpr) hp

lemma score_midpoint (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p u l : ℝ) (y : ℤ) :
    2 * X.score a p u y ω ≤ X.score a p (u+l) y ω + X.score a p (u-l) y ω := by
  obtain ⟨_,hw⟩ := score_winner hn hd a p u y
  linarith only [(hw.add_tilt l).le_score hn hd,(hw.sub_tilt l).le_score hn hd]

/-- The common centring v need not be the speed of either nearby tilt. -/
lemma HasScore.penalty (h : X.HasScore a p u x y ω q)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (l v ξ : ℝ) :
    q - p*v + l * |(x : ℝ) - y - ξ*p| ≤
      max (X.score a p (u+l) y ω - p*v - l*ξ*p) (X.score a p (u-l) y ω - p*v + l*ξ*p) := by
  rcases le_total 0 ((x : ℝ) - y - ξ*p) with hs | hs
  · rw [abs_of_nonneg hs]
    exact le_max_of_le_left (by linarith only [(h.add_tilt l).le_score hn hd])
  · rw [abs_of_nonpos hs]
    exact le_max_of_le_right (by linarith only [(h.sub_tilt l).le_score hn hd])

end Diagram

end TetrominoDeposition.Ages
