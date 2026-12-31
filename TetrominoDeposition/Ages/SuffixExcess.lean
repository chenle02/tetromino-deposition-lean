/-
Le Chen. Detecting strict excess on finite grids of suffix durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SuffixGrid
public import TetrominoDeposition.Ages.PathTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {r e : ℝ}

lemma suffix_threshold_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (u : ℝ) (g : ℤ → ℤ → ℝ → ℝ) (hg : ∀ x y, Continuous (g x y)) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧ g x y p < q) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, ∃ x q,
      X.HasScore (e-p) p u x y ω q ∧ g x y p < q := by
  apply suffixGrid_iff hr
  rintro p hp ⟨y,hy,x,q,hq,hs⟩
  obtain ⟨t,ht,b,hb,hgt⟩ := hq.rational hn hp.1 (hp.2.trans hre) (hg x y) hs
  exact ⟨t,ht,y,hy,x,b,hb,hgt⟩

/-- The drift v and the penalty coefficient l are arbitrary. -/
lemma suffix_excess_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (u v l ξ z : ℝ) :
    (∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z < q - p*v + l*|(x : ℝ)-y-ξ*p|) ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z < q - p*v + l*|(x : ℝ)-y-ξ*p| := by
  let g := fun x y : ℤ => fun p : ℝ => z + p*v - l*|(x : ℝ)-y-ξ*p|
  have hg (x y : ℤ) : Continuous (g x y) := by unfold g; fun_prop
  have he (x y : ℤ) (p q : ℝ) : g x y p < q ↔ z < q - p*v + l*|(x : ℝ)-y-ξ*p| := by
    unfold g
    constructor <;> intro h <;> linarith only [h]
  simpa only [he] using suffix_threshold_grid hn hr hre F u g hg

lemma mem_excess_iff_grid (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (u l H ξ z : ℝ) (i j : ℤ) :
    ω ∈ X.excess u r l H ξ e z i j ↔
    ∃ n, ∃ p ∈ suffixGrid r n, ∃ y ∈ Icc i j, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z * H < q - p * X.speed u + (l/2) * |(x : ℝ) - y - ξ*p| := by
  simpa only [excess,mem_ofPred_eq,Finset.mem_Icc,mem_Icc] using
    suffix_excess_grid hn hr hre (Finset.Icc i j) u (X.speed u) (l/2) ξ (z*H)

end Diagram

end TetrominoDeposition.Ages
