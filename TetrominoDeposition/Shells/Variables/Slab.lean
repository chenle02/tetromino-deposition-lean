/-
Le Chen. The ordinary input at one deterministic slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ AxisZ)

/-- A deterministic shell boundary carries no ordinary launch almost surely. -/
def Clear (I : Band) (X : AxisZ) : Prop :=
  ∀ z, ¬ Launch X (left I) z ∧ ¬ Launch X (right I) z

def budget (S : Scales) (I : Band) (u h x : ℝ) : ℝ :=
  u + Real.log (2 + span I / max 1 h) + Real.log (2 + x / S.errW (span I))

/-- Ordinary paths only. Both layers at either face are tested, at
positive duration. The displacement in Φ is signed. -/
def Slab (S : Scales) (v : ℝ) (F : Shape) (ε C : ℝ) (k : ℕ)
    (I : Band) (u : ℝ) (X : AxisZ) : Prop :=
  ∀ a b, IsLayer none a → IsLayer none b →
    left I ≤ time a → time b ≤ right I → time a < time b →
    ∀ x y : ℤ,
      let h := time b - time a
      let z := (y : ℝ) - x
      let A := budget S I u h (min |(x : ℝ)| |(y : ℝ)|)
      (∀ p, Endpoints X none a b x y p →
        (1-ε) * F.Φ h z - C * S.errB h * A^k ≤ p.cost v) ∧
      (|z| ≤ F.q * h → C * A^k ≤ h → ∃ p, Endpoints X none a b x y p ∧
        p.cost v ≤ (1+ε) * F.Φ h z + C * S.errB h * A^k)

/-- P:tt-cost, restricted to centre zero and a deterministic translate
of a single slab. Q is the law of one stored half. The event belongs to
the sigma algebra of the increments in that slab. There is no exchange
or simultaneous control over shells in this input. -/
def OneSlab (Q : Measure RecordZ) (S : Scales) (v : ℝ)
    (F : Shape) (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 1 ≤ C ∧ 1 ≤ k ∧
    ∀ I : Band, ∀ u : ℝ, 1 ≤ u →
      ∃ A : Set RecordZ, MeasurableSet A ∧
        Q.real {x | crop I x ∉ A} ≤ C * Real.exp (-u) ∧
        ∀ X : AxisZ, RegularAxis X → Clear I X →
          crop I (side I.1 X) ∈ A → Slab S v F ε C k I u X

/-- B₀ is chosen before the tolerance. The cone, the smaller support
threshold and the constants may depend on that tolerance. -/
def LineCosts (Q : Measure RecordZ) (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    ∃ F : Shape, F.Valid S v B₀ ∧ OneSlab Q S (v 0) F ε

end TetrominoDeposition.Shells.Variables
