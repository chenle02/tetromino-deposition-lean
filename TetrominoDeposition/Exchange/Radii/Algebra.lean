/-
Le Chen. The exchange and the fillings at one radius, from X06, and the four assignments
of the weights. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OperationsTarget
import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Cell (AxisZ Copies Horizon exchangeAt fillAt)

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {μ : Measure Clock} {τ : Measure Cut}
  {b c : Horizon} {w : Ordered.Weights Pairs}

/-- The weight of the exterior copy k with the interior of the copy i. -/
def value (swap : Horizon → Pairs → Pairs) (w : Ordered.Weights Pairs) (b : Horizon)
    (z : Pairs) (k i : Bool) : ℝ × ℝ := if k = i then w z k else w (swap b z) k

lemma value_self (z : Pairs) (i : Bool) : value swap w b z i i = w z i := by simp [value]

lemma value_swap (op : Operations C A G swap fill) (z : Pairs) (k i : Bool) :
    value swap w b (swap b z) k i = value swap w b z k (!i) := by
  cases k <;> cases i <;> simp [value, op.twice b z]

/-- The fixed part of a radius, for any shell test and windows. The copies are
exchanged on the hole c = C_r and filled on the smaller hole b = I_r. -/
def radius (swap : Horizon → Pairs → Pairs) (fill : Horizon → Pairs → Clock × Clock → Pairs)
    (w : Ordered.Weights Pairs) (b c : Horizon) (shell : Set Pairs)
    (windows : Bool → Set Pairs) : Ordered.Radius Pairs (Clock × Clock) where
  swap := swap c
  fill := fill b
  flip := Prod.swap
  shell := shell
  windows := windows
  value := value swap w c

/-- The clauses of `Ordered.FixedLaws` that do not mention the tests. -/
lemma fixed_part [IsProbabilityMeasure μ] (op : Operations C A G swap fill)
    (law : OperationLaws C A G swap fill μ τ) (hb : b ≤ c) :
    MeasurePreserving (swap c) (Ordered.jointLaw τ μ) (Ordered.jointLaw τ μ) ∧
    Involutive (swap c) ∧
    MeasurePreserving (uncurry (fill b)) ((Ordered.jointLaw τ μ).prod (μ.prod μ))
      (Ordered.jointLaw τ μ) ∧
    (∀ z v v', fill b (fill b z v) v' = fill b z v') ∧
    MeasurePreserving (Prod.swap : Clock × Clock → Clock × Clock) (μ.prod μ) (μ.prod μ) ∧
    ∀ z v, fill b (swap c z) v.swap = swap c (fill b z v) :=
  ⟨law.swap_law c, op.twice c, law.fill_law b, op.overwrite b, Measure.measurePreserving_swap,
    op.commute b c hb⟩

/-- A later radius, with holes b' and c', is exchanged inside the hole that an
earlier one fills. -/
lemma nested (op : Operations C A G swap fill) {b' c' : Horizon} (hc : c' ≤ b) {s s' : Set Pairs}
    {v v' : Bool → Set Pairs} (hs : ∀ z, swap c' z ∈ s ↔ z ∈ s) :
    Ordered.Nested (radius swap fill w b c s v) (radius swap fill w b' c' s' v') :=
  ⟨fun z a => op.inside b c' hc z a, hs⟩

/-- Two pairs with the same fillings are equal, or agree off the hole at the
same good cuts. So a test that reads the cuts and the exterior is the same. -/
lemma same_test (op : Operations C A G swap fill) {T : Set Pairs}
    (hT : ∀ z ∈ G, ∀ z' ∈ G, z.1 = z'.1 → SameOutside b (view C A z) (view C A z') →
      (z ∈ T ↔ z' ∈ T)) {z z' : Pairs} (h : ∀ v, fill b z v = fill b z' v) :
    z ∈ T ↔ z' ∈ T := by
  rcases (op.outside b z z').1 h with rfl | ⟨h1, h2, h3, h4⟩
  · rfl
  · exact hT z h1 z' h2 h3 h4

/-- A filling is seen only through the hole: a test on the exterior is kept. -/
lemma fill_test (op : Operations C A G swap fill) {T : Set Pairs}
    (hT : ∀ z ∈ G, ∀ z' ∈ G, z.1 = z'.1 → SameOutside b (view C A z) (view C A z') →
      (z ∈ T ↔ z' ∈ T)) (z : Pairs) (v : Clock × Clock) : fill b z v ∈ T ↔ z ∈ T :=
  same_test op hT fun v' => op.overwrite b z v v'

/-- The exchange commutes with a test that is symmetric on the good set. -/
lemma swap_test (op : Operations C A G swap fill) {T : Set Copies}
    (hT : ∀ X, exchangeAt b X ∈ T ↔ X ∈ T) (z : Pairs) :
    view C A (swap b z) ∈ T ↔ view C A z ∈ T := by
  by_cases hz : z ∈ G
  · rw [(op.swap_good b z hz).2]; exact hT _
  · rw [(op.off b z hz).1]

end TetrominoDeposition.Exchange.Radii
