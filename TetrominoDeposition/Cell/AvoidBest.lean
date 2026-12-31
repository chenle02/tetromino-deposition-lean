/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidPick

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma avoid_best_spec (hx : good X.1) (T : Time) (u : ℝ) (F : ℤ → Set Time) :
    (avoidBest T u F X = none ↔ avoidFamily T F X = ∅) ∧
    ∀ l, avoidBest T u F X = some l → l ∈ avoidFamily T F X ∧
      IsGreatest (wordPay u '' avoidFamily T F X) (wordPay u l) := by
  rcases (avoidFamily T F X).eq_empty_or_nonempty with h|h
  · have he : avoidBest T u F X = none := by
      apply pick_default
      intro l hl
      exact (Set.notMem_empty l) (h ▸ hl.1)
    simp [he,h]
  obtain ⟨l,hl⟩ := avoid_winner u (avoid_family_finite hx X.2 T F) h
  have he : avoidBest T u F X = some l := avoid_pick_eq hl
  refine ⟨⟨fun hh => by simp [he] at hh,fun hh => (h.ne_empty hh).elim⟩,?_⟩
  rintro k hk
  rw [he] at hk
  obtain rfl := Option.some.inj hk
  exact ⟨hl.1,avoid_greatest hl⟩

lemma avoid_best_same (hx : good X.1) (hy : good Y.1) (he : sameExterior T F X Y)
    (u : ℝ) : avoidBest T u F X = avoidBest T u F Y := by
  unfold avoidBest avoidPick
  rw [avoid_family_same hx hy he]

end Chord

end TetrominoDeposition.Cell
