/-
Le Chen. Replacing a block of launches in a ring word. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.Lift.RingLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

attribute [local instance] Lift.wordSpace Lift.wordSingleton

namespace BlockReplace

variable {L : ℕ} [NeZero L]

/-- Some i reads column i and none reads the spatial mean. -/
def readout (z : Option (ZMod L)) (f : Surface L) : ℝ :=
  match z with
  | some i => f i
  | none => mean f

def height (z : Option (ZMod L)) (a w u : List (Letter L)) : ℝ :=
  readout z (run u (run w (run a 0)))

/-- The comparison reads just the prefix and suffix. The centre is v s. -/
def proxy (z : Option (ZMod L)) (c : ℝ) (a u : List (Letter L)) : ℝ :=
  readout z (fun i => peak (run a 0) + c + run u 0 i)

end BlockReplace

open BlockReplace

/-- Marginal moment bounds suffice, in particular for a fresh block with
the same law. Take the two blocks equal to use only the gap estimate. -/
def BlockReplace.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (z : Option (ZMod L)) (c : ℝ),
    Measurable (fun p : List (Letter L) × List (Letter L) => proxy z c p.1 p.2) ∧
    (∀ a w u : List (Letter L), Fits w → Fits u →
      |BlockReplace.height z a w u - proxy z c a u| ≤ Passages.flatRange a + Passages.cost w c ∧
      ∀ d : ℝ, (∀ i, run w 0 i ≤ c - d) → BlockReplace.height z a w u ≤ proxy z c a u - d) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a w w' u : Ω → List (Letter L)) (M : ℝ),
      Measurable a → Measurable w → Measurable w' → Measurable u →
      (∀ᵐ ω ∂P, Fits (a ω)) → (∀ᵐ ω ∂P, Fits (w ω)) →
      (∀ᵐ ω ∂P, Fits (w' ω)) → (∀ᵐ ω ∂P, Fits (u ω)) →
      Integrable (fun ω => ((a ω).length : ℝ)) P →
      Integrable (fun ω => ((u ω).length : ℝ)) P →
      let R := fun ω => Passages.flatRange (a ω)
      let D := fun b : Ω → List (Letter L) => fun ω => Passages.cost (b ω) c
      MemLp R 4 P → lpNorm R 4 P ≤ M →
      MemLp (D w) 4 P → lpNorm (D w) 4 P ≤ M →
      MemLp (D w') 4 P → lpNorm (D w') 4 P ≤ M →
      let F := fun b : Ω → List (Letter L) => fun ω => BlockReplace.height z (a ω) (b ω) (u ω)
      let Q := fun ω => proxy z c (a ω) (u ω)
      Integrable Q P ∧ MemLp (F w - Q) 4 P ∧ lpNorm (F w - Q) 4 P ≤ 2 * M ∧
      MemLp (F w - F w') 4 P ∧ lpNorm (F w - F w') 4 P ≤ 4 * M

end TetrominoDeposition.Ring
