/-
Target-independent assembly lemmas for `boxInput` test families: monotonicity of
`closeSites`, pulling a measurable test from a smaller box into a larger box (via
`BoxRestrict.restrict` and `restrict_box`), measurability of finite unions of tests on
one box domain, and a real-measure union bound. Used for dyadic radii and `F e` families
once the deterministic comparison statements arrive, and independent of them.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.BoxRestrict
public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix

lemma closeSites_mono {i : ℤ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : closeSites i r₁ ⊆ closeSites i r₂ :=
  fun _z hz => le_trans hz h

lemma pull_test_of_smaller_box {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Ω → Counts) (w : Ω → Noise) {Z Z' : Set ℤ}
    {A B A' B' : Graphical.Time} (hZsub : Z' ⊆ Z) (hA : A ≤ A') (hA'B' : A' ≤ B') (hB : B' ≤ B)
    {G : Set (Z' → Graphical.Time → ℕ × ℝ)} (hG : MeasurableSet G)
    (hm : ∀ᵐ ω ∂P, ∀ z, Monotone (n ω z)) :
    ∃ F : Set (Z → Graphical.Time → ℕ × ℝ), MeasurableSet F ∧
      (∀ᵐ ω ∂P, boxInput n w Z A B ω ∈ F ↔ boxInput n w Z' A' B' ω ∈ G) := by
  refine ⟨restrict hZsub A' B' ⁻¹' G, restrict_measurable hZsub A' B' hG, ?_⟩
  filter_upwards [hm] with ω hmω
  change restrict hZsub A' B' (boxInput n w Z A B ω) ∈ G ↔ _
  rw [restrict_box hZsub hmω hA hA'B' hB]

lemma measurableSet_box_biUnion {Z : Set ℤ} (s : Finset ℕ)
    (F : ℕ → Set (Z → Graphical.Time → ℕ × ℝ)) (hF : ∀ e, MeasurableSet (F e)) :
    MeasurableSet (⋃ e ∈ s, F e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (hF a).union ih

lemma real_biUnion_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*} (I : Finset ι)
    (E : ι → Set Ω) {q : ℝ} (h : ∀ j ∈ I, P.real (E j) ≤ q) :
    P.real (⋃ j ∈ I, E j) ≤ (I.card : ℝ) * q := by
  classical
  exact (measureReal_biUnion_finset_le I E).trans
    ((Finset.sum_le_sum h).trans (by rw [Finset.sum_const, nsmul_eq_mul]))

end TetrominoDeposition.Mix.SlopeRange
