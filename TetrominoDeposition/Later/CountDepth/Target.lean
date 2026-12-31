/-
Le Chen. L:count-depth, dependence on earlier columns at a fixed count. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.SearchTarget
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Later

/-- The word is chronological. The incoming search scans it from the end,
skipping any ranks. The uniform product law concerns just the m anchors.
For a step from a+b to a+c the distance is the absolute value of the
least absolute residue of the displacement. -/
def CountDependence.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L →
    (∀ (m : ℕ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Ω → Fin m → ZMod L),
      HasLaw A (Measure.pi fun _ : Fin m => uniformOn (univ : Set (ZMod L))) P →
      ∀ z : ZMod L,
        let D := fun ω => Ring.depth .output (List.ofFn (A ω)) z
        (∀ k : ℕ, 1 ≤ k → P.real {ω | k ≤ D ω} ≤ (m.choose k : ℝ) * (24 / (L : ℝ)) ^ k) ∧
        Integrable (fun ω => Real.exp (D ω)) P ∧
        (∫ ω, Real.exp (D ω) ∂P) ≤ Real.exp (24 * Real.exp 1 * m / L)) ∧
    (∀ (A : List (ZMod L)) z, Ring.depth .output A z ≤ A.length ∧
      ∀ k, Ring.seek .output A z k ↔ k ≤ Ring.depth .output A z) ∧
    (∀ (w : List (Ring.Letter L)), Ring.Fits w → ∀ z,
      let A := w.map Prod.fst
      Ring.run w 0 z ≤ 4 * (Ring.depth .output A z : ℝ) ∧
      ∀ (J : Set (ZMod L)) (f h : Ring.Surface L), EqOn f h Jᶜ →
        Ring.run w f z ≠ Ring.run w h z → ∃ k, ∃ y ∈ J, Ring.reach .output A z y k) ∧
    ∀ (a : ZMod L), ∀ b ∈ Cell.outputs, ∀ c ∈ Cell.inputs,
      ((a + (c : ZMod L)) - (a + (b : ZMod L))).valMinAbs.natAbs ≤ 4

end TetrominoDeposition.Later
