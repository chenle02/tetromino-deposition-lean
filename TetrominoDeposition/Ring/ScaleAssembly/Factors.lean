/-
Le Chen. Common comparison factors for the ring estimates. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleAssembly.Target
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring.ScaleAssembly

open Crossover

lemma widen {k K c C x r : ℝ} (h : k ≤ c ∧ C ≤ K) (hr : 0 ≤ r)
    (hx : bounds c C x r) : bounds k K x r :=
  ⟨(mul_le_mul_of_nonneg_right h.1 hr).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right h.2 hr)⟩

/-- Both implications remain available at the matching time. -/
lemma widen_table {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → Surface L} {B : ℝ → ℝ} {t T c C k K : ℝ}
    (h : k ≤ c ∧ C ≤ K) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (tab : ScaleTable P H B T t c C) : ScaleTable P H B T t k K := by
  obtain ⟨hd, hv, hu, early, late⟩ := tab
  refine ⟨hd, hv, hu, ?_, ?_⟩
  · intro he
    obtain ⟨d, v, u⟩ := early he
    exact ⟨widen h (by positivity) d, widen h (by positivity) v, widen h (by positivity) u⟩
  · intro hl
    obtain ⟨d, v, u⟩ := late hl
    exact ⟨widen h (by positivity) d, widen h (by positivity) v, widen h (by positivity) u⟩

/-- Enclose the speed, Poisson, fixed-count and rate intervals. -/
lemma factors {x X y Y z Z a A : ℝ} (hx : 0 < x) (hX : x ≤ X)
    (hy : 0 < y) (hz : 0 < z) (ha : 0 < a) :
    ∃ k K : ℝ, 0 < k ∧ k ≤ K ∧ (k ≤ x ∧ X ≤ K) ∧ (k ≤ y ∧ Y ≤ K) ∧
      (k ≤ z ∧ Z ≤ K) ∧ (k ≤ a ∧ A ≤ K) := by
  let k := min (min x y) (min z a)
  let K := max (max X Y) (max Z A)
  have low : k ≤ x := (min_le_left _ _).trans (min_le_left _ _)
  have high : X ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨k, K, lt_min (lt_min hx hy) (lt_min hz ha), low.trans (hX.trans high),
    ⟨low, high⟩, ?_, ?_, ?_⟩ <;> simp [k, K, min_le_iff, le_max_iff]

end TetrominoDeposition.Ring.ScaleAssembly
