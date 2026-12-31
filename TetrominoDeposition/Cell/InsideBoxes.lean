/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.CutBarrier

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma run_inside (hn : good n) (h₀ : budget n (fun _ => true) t 0 < q)
    (h₁ : budget n (fun _ => true) t y < q) (u b : ℝ) :
    inside (-q : ℤ) (2*q+2) (runPair y u b) (packet t q n B) := by
  apply inside_barrier (by simp only [fitsCut,runPair,beginRace]; omega)
  intro j hj
  have hj' : (q:ℝ) ≤ |(j:ℝ)| := by
    rcases hj with h|h
    · exact (show (q:ℝ) ≤ -(j:ℝ) by exact_mod_cast (show (q:ℤ) ≤ -j by omega)).trans
        (neg_le_abs _)
    · exact (show (q:ℝ) ≤ (j:ℝ) by exact_mod_cast h).trans (le_abs_self _)
  have hr := ((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 n hn.1 B).2
  unfold score
  rw [line_projection]
  change max ((applyPair (start y (b-u*y)) (keepOrdinary (packet t q n B))).left j)
    ((applyPair (start y (b-u*y)) (keepOrdinary (packet t q n B))).right j) = ⊥
  rw [pair_entries]
  apply le_bot_iff.mp
  apply max_le
  · apply le_of_eq
    by_contra he
    exact h₀.not_ge (hj'.trans (search_budget hn hr he))
  · apply le_of_eq
    by_contra he
    exact h₁.not_ge (hj'.trans (search_budget hn hr he))

lemma eventual_inside (hn : good n) (y : ℤ) (t : Time) :
    ∀ᶠ q : ℕ in atTop, ∀ (B : Bits) (u b : ℝ),
      ¬ exits (runPair y u b) t q n B ∧
      moved (-q : ℤ) (2*q+2) (runPair y u b) (packet t q n B) =
        lineWord (runPair y u b) (packet t q n B) := by
  let C : Bits := fun _ => true
  obtain ⟨r,hr⟩ := exists_nat_gt (max (budget n C t 0) (budget n C t y))
  filter_upwards [eventually_ge_atTop r] with q hq B u b
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp (hr.trans_le (Nat.cast_le.mpr hq))
  have h := run_inside (B:=B) hn h₀ h₁ u b
  exact ⟨fun g => g h,moved_inside h⟩

end Competition

end TetrominoDeposition.Cell
