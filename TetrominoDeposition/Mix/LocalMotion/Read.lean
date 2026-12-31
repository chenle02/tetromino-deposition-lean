/-
Le Chen. Motion test: a small box read from a larger one, and the clocks and
the noise of a box as measurable functions of what the box shows.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Cut

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time)

variable {Z Z' : Set ℤ} {A B A' B' : Time}

/-- The view of the box Z' during [A',B'] inside a view of the box Z. -/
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
  have a1 := clamp_ge h2 s
  have a2 : clampTime A' B' s ≤ B' := min_le_right _ _
  simp only [restrict, boxInput]
  rw [clamp_in (h1.trans a1) (a2.trans h3), clamp_in h1 (h2.trans h3)]
  have m1 := hm z h1
  have m2 := hm z a1
  refine Prod.ext ?_ ?_
  · dsimp only; omega
  · dsimp only; ring

/-- The clocks shown by a box, zero elsewhere. -/
def seenCounts (Z : Set ℤ) (g : Z → Time → ℕ × ℝ) : Counts := by
  classical
  exact fun z t => if h : z ∈ Z then (g ⟨z, h⟩ t).1 else 0

/-- The noise shown by a box, zero elsewhere. -/
def seenNoise (Z : Set ℤ) (g : Z → Time → ℕ × ℝ) : Noise := by
  classical
  exact fun z t => if h : z ∈ Z then (g ⟨z, h⟩ t).2 else 0

lemma seen_counts {S : Type*} (N : S → Counts) (W : S → Noise) (ω : S) :
    seenCounts Z (boxInput N W Z A B ω) = cutCounts Z A B (N ω) := by
  funext z t
  by_cases h : z ∈ Z <;> simp [seenCounts, cutCounts, boxInput, h]

lemma seen_noise {S : Type*} (N : S → Counts) (W : S → Noise) (ω : S) :
    seenNoise Z (boxInput N W Z A B ω) = cutNoise Z A B (W ω) := by
  funext z t
  by_cases h : z ∈ Z <;> simp [seenNoise, cutNoise, boxInput, h]

lemma seenCounts_measurable (Z : Set ℤ) : Measurable (seenCounts Z) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  by_cases h : z ∈ Z
  · simp only [seenCounts, h, dite_true]
    exact ((measurable_pi_apply t).comp (measurable_pi_apply _)).fst
  · simp only [seenCounts, h, dite_false]
    exact measurable_const

lemma seenNoise_measurable (Z : Set ℤ) : Measurable (seenNoise Z) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  by_cases h : z ∈ Z
  · simp only [seenNoise, h, dite_true]
    exact ((measurable_pi_apply t).comp (measurable_pi_apply _)).snd
  · simp only [seenNoise, h, dite_false]
    exact measurable_const

end TetrominoDeposition.Mix.LocalMotion
