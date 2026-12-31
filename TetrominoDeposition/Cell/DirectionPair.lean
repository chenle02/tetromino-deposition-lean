module

public import TetrominoDeposition.Cell.DirectionSwap
public import TetrominoDeposition.Cell.DirectionExtreme

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {n : Counts} {m : Marks} {t : Time} {x i y z q k : ℤ} {h a K : ℝ}

/-- Compare the tilted input with the flat input at the second output.
An ordered pair uses the tilted winner, a reversed pair uses exchange. -/
lemma other_path (hn : good n) (ha : 0 < h*y)
    (hz : k ∈ weightsAt n m 0 t z 0) (hk : (k:ℝ) = height n m t 0 0)
    (hi : q ∈ weightsAt n m 0 t i y) (hq : (q:ℝ) = height n m t 0 y)
    (hgain : K/4 < height n m t h 0 - height n m t 0 0 - h*z)
    (hi₁ : K/4 ≤ h*((i:ℝ)-z)) (hi₂ : h*((i:ℝ)-z) ≤ a)
    (hd : diff n m t h y ≤ a) :
    ∃ j w : ℤ, w ∈ weightsAt n m 0 t j 0 ∧
      height n m t 0 0 ≤ (w:ℝ) + a ∧ K/4 ≤ h*((j:ℝ)-z) := by
  obtain ⟨Y,r,hr,he⟩ := ht_winner hn m t h 0
  rcases le_or_gt (h*Y) (h*i) with hle | hgt
  · refine ⟨Y,r,hr,?_,(endpoint_gap (flat_offer hn hr) (by rw [he]; exact hgain)).le⟩
    have hu := ht_offer hn hz h
    rw [hk,← he] at hu
    have h₁ := tilted_loss hu
    rw [mul_sub] at h₁ hi₂
    linarith
  obtain ⟨w,hw,hb⟩ := swap_loss hn ha hgt hr hi he hq
  exact ⟨i,w,hw,by linarith,hi₁⟩

lemma bracket {lo hi : ℤ × ℤ} (hl : Extreme n m t a false lo) (hu : Extreme n m t a true hi)
    (hx : q ∈ weightsAt n m 0 t x 0) (he : height n m t 0 0 ≤ (q:ℝ) + a) :
    (lo.1:ℝ) ≤ x ∧ (x:ℝ) ≤ hi.1 := by
  constructor
  · apply Int.cast_le.mpr
    exact neg_le_neg_iff.mp (hl.bound x q hx he)
  · exact Int.cast_le.mpr (hu.bound x q hx he)

lemma separation {lo hi : ℤ × ℤ} (hl : Extreme n m t a false lo)
    (hu : Extreme n m t a true hi)
    (hx : q ∈ weightsAt n m 0 t x 0) (he : height n m t 0 0 ≤ (q:ℝ) + a)
    (hz : k ∈ weightsAt n m 0 t z 0) (hk : height n m t 0 0 ≤ (k:ℝ) + a) :
    h*((x:ℝ)-z) ≤ |h| * ((hi.1:ℝ)-lo.1) := by
  have h₁ := bracket hl hu hx he
  have h₂ := bracket hl hu hz hk
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

end TetrominoDeposition.Cell.Direction
