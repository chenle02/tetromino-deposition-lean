/- Reading a smaller box from a larger one on `boxInput` spaces, with measurability. Adapted from
`Mix/LocalMotion/Read.lean` (`restrict`, `restrict_box`), with the two-line `clampTime` helpers
included so this module is self-contained on `SlopeRange` and `LocalTarget`. Putting tests defined on
smaller boxes into larger dyadic boxes is the standard scale-assembly step for
`UniformSpatialSlope` and `UniformRange`. -/
module

public import TetrominoDeposition.Mix.SlopeRange.BoxCylinders

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical (Counts Time)
open TetrominoDeposition.Mix (clampTime boxInput)

variable {Z Z' : Set ℤ} {A B A' B' v : Time}

lemma clampTime_below_eq (hAB : A ≤ B) (h : v ≤ A) : clampTime A B v = A := by
  rw [clampTime, max_eq_left h, min_eq_left hAB]

lemma clampTime_in (h : A ≤ v) (h' : v ≤ B) : clampTime A B v = v := by
  rw [clampTime, max_eq_right h, min_eq_left h']

lemma clampTime_ge (hAB : A ≤ B) (v : Time) : A ≤ clampTime A B v :=
  le_min (le_max_left _ _) hAB

/-- The view of the box `Z'` during `[A', B']` inside a view of the box `Z`. -/
def restrict (h : Z' ⊆ Z) (A' B' : Time) (g : Z → Time → ℕ × ℝ) : Z' → Time → ℕ × ℝ :=
  fun z s => ((g ⟨z, h z.2⟩ (clampTime A' B' s)).1 - (g ⟨z, h z.2⟩ A').1,
    (g ⟨z, h z.2⟩ (clampTime A' B' s)).2 - (g ⟨z, h z.2⟩ A').2)

lemma restrict_measurable (h : Z' ⊆ Z) (A' B' : Time) : Measurable (restrict h A' B') := by
  have v (z : Z') (s : Time) : Measurable fun g : Z → Time → ℕ × ℝ => g ⟨z, h z.2⟩ s :=
    (measurable_pi_apply s).comp (measurable_pi_apply _)
  refine Measurable.of_eval fun z => Measurable.of_eval fun s => ?_
  exact ((v z _).fst.sub (v z _).fst).prodMk ((v z _).snd.sub (v z _).snd)

lemma restrict_box {S : Type*} {N : S → Counts} {W : S → Noise} {ω : S} (h : Z' ⊆ Z)
    (hm : ∀ z, Monotone (N ω z)) (h1 : A ≤ A') (h2 : A' ≤ B') (h3 : B' ≤ B) :
    restrict h A' B' (boxInput N W Z A B ω) = boxInput N W Z' A' B' ω := by
  funext z s
  have a1 := clampTime_ge h2 s
  have a2 : clampTime A' B' s ≤ B' := min_le_right _ _
  simp only [restrict, boxInput]
  rw [clampTime_in (h1.trans a1) (a2.trans h3), clampTime_in h1 (h2.trans h3)]
  have m1 := hm z h1
  have m2 := hm z a1
  refine Prod.ext ?_ ?_
  · dsimp only; omega
  · dsimp only; ring

end TetrominoDeposition.Mix.SlopeRange
