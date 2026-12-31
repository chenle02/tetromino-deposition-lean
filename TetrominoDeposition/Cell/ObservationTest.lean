module

public import TetrominoDeposition.Cell.Rebuild

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

/-- A finite set of observation times suffices. A test can read all
sites and both colours at each of these times. -/
def Sees (s : Finset Time) (D : Set ClockField) : Prop :=
  ∀ x y : ClockField, (∀ p, ∀ t ∈ s, x p t = y p t) → (x ∈ D ↔ y ∈ D)

def test (D : Set ClockField) : ClockField → ℝ≥0∞ := D.indicator 1

lemma test_meas {D : Set ClockField} (h : MeasurableSet D) : Measurable (test D) :=
  measurable_const.indicator h

variable {s : Finset Time} {D : Set ClockField} {a b : Time}

lemma Sees.eq (h : Sees s D) {x y : ClockField} (he : ∀ p, ∀ t ∈ s, x p t = y p t) :
    test D x = test D y := by
  by_cases hx : x ∈ D
  · simp [test, hx, (h x y he).mp hx]
  · simp [test, hx, mt (h x y he).mpr hx]

lemma Sees.original (h : Sees s D) (he : ∀ t ∈ s, t ∉ Ioo a b) (hab : a ≤ b)
    {x : ClockField} (hx : ∀ i, x i 0 = 0 ∧ Monotone (x i)) (p : Tag) :
    test D (rebuild p a b (binCount p a b x, exterior p a b x)) = test D x := by
  refine h.eq fun q t ht => ?_
  simpa using (rebuild_eq (p := p) (q := q) hab (he t ht) hx 0)

lemma Sees.extra (h : Sees s D) (he : ∀ t ∈ s, t ∉ Ioo a b) (hab : a ≤ b)
    {x : ClockField} (hx : ∀ i, x i 0 = 0 ∧ Monotone (x i)) (p : Tag) :
    test D (rebuild p a b (binCount p a b x + 1, exterior p a b x)) =
      test D (insertAt p b x) :=
  h.eq fun _ t ht => rebuild_eq hab (he t ht) hx 1

lemma Sees.location (h : Sees s D) (he : ∀ t ∈ s, t ∉ Ioo a b)
    (p : Tag) (x : ClockField) {u : Time} (hu : u ∈ Ioc a b) :
    test D (insertAt p u x) = test D (insertAt p b x) := by
  refine h.eq fun q t ht => ?_
  have hu' : u ≤ t ↔ b ≤ t :=
    ⟨fun h₁ => le_of_not_gt fun h₂ => he t ht ⟨hu.1.trans_le h₁,h₂⟩,hu.2.trans⟩
  simp only [insertAt, hu']

end TetrominoDeposition.Cell
