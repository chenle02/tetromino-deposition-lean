/-
Le Chen. S6 insertion. Ordered finite-dimensional witnesses on the whole cube. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeProject

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

variable {J : Type}

def cubePad (I : Finset J) (x : CubeBits I) (j : J) : Bool := by
  classical
  exact if h : j ∈ I then x ⟨j,h⟩ else false

/-- Pad both sides by the same value outside the given coordinates. -/
def cubeLift (I : Finset J) (w : CubePairs I) : CubePairs J := by
  classical
  refine ⟨(cubePad I w.val.1, cubePad I w.val.2), ?_⟩
  intro j
  change cubePad I w.val.1 j ≤ cubePad I w.val.2 j
  by_cases hj : j ∈ I
  · simpa only [cubePad, dite_eq_left hj] using w.property ⟨j,hj⟩
  · simp [cubePad, hj]

lemma cube_lift_fst (I : Finset J) :
    (cubeSlice I ∘ cubeFirst) ∘ cubeLift I = cubeFirst := by
  funext w i
  change cubePad I w.val.1 i.val = w.val.1 i
  simp [cubePad, i.property]

lemma cube_lift_snd (I : Finset J) :
    (cubeSlice I ∘ cubeSecond) ∘ cubeLift I = cubeSecond := by
  funext w i
  change cubePad I w.val.2 i.val = w.val.2 i
  simp [cubePad, i.property]

lemma cube_fits [Countable J] (μ ν : Measure (CubeBits J))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (CubeBits J), MeasurableSet A → IsUpperSet A → μ.real A ≤ ν.real A)
    (I : Finset J) : ∃ ρ, CubeFit μ cubeFirst I ρ ∧ CubeFit ν cubeSecond I ρ := by
  classical
  have hm := (cube_slice_cont I).measurable
  have hI (A : Set (CubeBits I)) (ha : IsUpperSet A) :
      μ.map (cubeSlice I) A ≤ ν.map (cubeSlice I) A := by
    have ma := (Set.to_countable A).measurableSet
    rw [Measure.map_apply hm ma, Measure.map_apply hm ma]
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
    exact h _ (hm ma) (ha.preimage (fun _ _ hxy i => hxy i.val))
  obtain ⟨π,hπ,h₁,h₂⟩ := cube_finite (μ.map (cubeSlice I)) (ν.map (cubeSlice I)) hI
  have ml : Measurable (cubeLift I) := measurable_of_countable _
  refine ⟨(π.map (cubeLift I)).toProbabilityMeasure, ?_, ?_⟩
  · change (π.map (cubeLift I)).map (cubeSlice I ∘ cubeFirst) = _
    rw [Measure.map_map ((cube_slice_cont I).comp cube_first_cont).measurable ml,
      cube_lift_fst]
    exact h₁
  · change (π.map (cubeLift I)).map (cubeSlice I ∘ cubeSecond) = _
    rw [Measure.map_map ((cube_slice_cont I).comp cube_second_cont).measurable ml,
      cube_lift_snd]
    exact h₂

end TetrominoDeposition.Shells.Insertion
