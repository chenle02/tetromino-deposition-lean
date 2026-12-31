module

public import TetrominoDeposition.Cell.Distinguish
public import TetrominoDeposition.Cell.ObservationTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

lemma point_le_iff {p : Tag} {T t : Time} {k : ℕ} {x : ClockField}
    (hr : regular (fun i => x (i,p.2))) (hk : k < x p T) :
    point x p T k ≤ t ↔ k < x p t := by
  constructor
  · intro hle
    exact lt_of_not_ge fun hl => (before_arrival hr hk hl).not_ge hle
  · exact fun hl => arrival_le (hr p.1).2.1 hl

lemma point_indices {p : Tag} {T t : Time} {x : ClockField}
    (hr : regular (fun i => x (i,p.2))) :
    ((Finset.range (x p T)).filter fun k => point x p T k ≤ t) =
      Finset.range (x p (min t T)) := by
  ext k
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
  constructor
  · rintro ⟨hk,hle⟩
    rcases min_choice t T with he|he
    · rw [he]
      exact (point_le_iff hr hk).mp hle
    · rwa [he]
  · intro h
    have hm : Monotone (x p) := (hr p.1).2.1
    have hk := h.trans_le (hm (min_le_right t T))
    exact ⟨hk,(point_le_iff hr hk).mpr (h.trans_le (hm (min_le_left t T)))⟩

lemma actual_count {p : Tag} {T t : Time} {x : ClockField}
    (hr : regular (fun i => x (i,p.2))) (D : Set ClockField) :
    (∑ k ∈ Finset.range (x p T),
      ((D ×ˢ Iic t).indicator (1 : ClockField × Time → ℝ≥0∞)) (x,point x p T k)) =
      (x p (min t T) : ℝ≥0∞) * test D x := by
  have h (k : ℕ) : ((D ×ˢ Iic t).indicator (1 : ClockField × Time → ℝ≥0∞))
      (x,point x p T k) = if point x p T k ≤ t then test D x else 0 := by
    by_cases hd : x ∈ D <;> by_cases hk : point x p T k ≤ t <;>
      simp [Set.indicator, hd, hk, test]
  simp only [h, ← Finset.sum_filter, point_indices hr,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul]

end TetrominoDeposition.Cell
