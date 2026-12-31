/-
Le Chen. Uniform comparison of smoothed offers on the rounded grid. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutChain
public import TetrominoDeposition.Gaussian.GridSites
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n d : ℕ} {C τ : ℝ} {D : ℝ≥0} {I : Finset ℤ}

lemma smooth_grid (hp : ProfileInput μ) (hw : Walk ν D)
    (hb : cutBound μ D n d τ (C * ((d:ℝ)/n) * τ))
    (hc : 0 < C) (ht : 0 < τ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hI : I.Nonempty) (hi : I ⊆ radius n) (f : ℤ → ℝ) :
    let J := I.image (gridRound d)
    |(∫ X, smoothScore n τ J f X ∂μ) - (∫ Y, smoothScore n τ J f Y ∂ν)| ≤ 3*C*τ := by
  intro J
  have hj : J.Nonempty := hI.image _
  let a := J.min' hj
  let b := J.max' hj
  have ha : a ∈ J := J.min'_mem hj
  have hb' : b ∈ J := J.max'_mem hj
  have hs : J ⊆ Finset.Icc (-2*(n:ℤ)) n := by
    intro j h
    obtain ⟨i,hmem,rfl⟩ := Finset.mem_image.mp h
    exact gridRound_mem hd hdn (hi hmem)
  have hv : ∀ i ∈ J, (d:ℤ) ∣ i := by
    intro j h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact dvd_mul_left _ _
  obtain ⟨k,hk,hkn⟩ := block_count hd (hv a ha) (hv b hb')
    (Finset.mem_Icc.mp (hs ha)).1 (Finset.mem_Icc.mp (hs hb')).2 (J.min'_le _ hb')
  have h := cut_chain hp hw hb ht hd hs hv ha hb' f k hk.le
  rw [hk,cut_right μ ν n τ f (x := b) (fun i h => J.le_max' i h),
    cut_left hp hw n ht hj f (x := a) (fun i h => J.min'_le i h)] at h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hd.trans hdn)
  refine h.trans ?_
  calc
    _ = (k * (d:ℝ) / n) * C * τ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr hkn) hc.le) ht.le

end TetrominoDeposition.Gaussian
