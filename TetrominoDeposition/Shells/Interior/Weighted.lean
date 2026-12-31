/-
Le Chen. The local exceptional event for a pair of labels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.WeightCover
public import TetrominoDeposition.Shells.Interior.WeightMarkov

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open MeasureTheory
open scoped Classical

lemma weighted_event (L R : Label) {k : ℕ} {a b c d : ℝ} {J : Set ℤ}
    (hk : 0 < k) (hl : L.Fits a b J k) (hr : R.Fits c d J k)
    {μ : Measure AxisZ} [IsProbabilityMeasure μ] {s t δ : ℝ} (hδ : 0 < δ)
    (E : Fin L.1 × Fin R.1 → Set AxisZ)
    (he : ∀ i, LocalSet s t (E i) ∧ μ.real (E i) ≤ δ/(2*(k:ℝ)*k)) :
    ∃ B, LocalSet s t B ∧ μ.real B ≤ δ ∧
      ∀ X, X ∉ B → (∑ i, if X ∈ E i then weights L R i else 0) < 1/2 := by
  let f (i) := (E i).indicator (fun _ => weights L R i)
  let B := {X | 1/2 ≤ ∑ i, f i X}
  have hm : MeasurableSet B := measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (he i).1.1))
  refine ⟨B,⟨hm,?_⟩,weight_markov L R hk hl hr hδ E
    (fun i => (he i).1.1) (fun i => (he i).2),?_⟩
  · intro X Y hx hy hs
    have eq (i) : f i X = f i Y := by
      have h : (X ∈ E i) = (Y ∈ E i) := (he i).1.2 X Y hx hy hs
      unfold f
      by_cases hi : X ∈ E i
      · rw [indicator_of_mem hi,indicator_of_mem (h ▸ hi)]
      · rw [indicator_of_notMem hi,indicator_of_notMem (show Y ∉ E i by rwa [← h])]
    change (1/2 ≤ ∑ i, f i X) = (1/2 ≤ ∑ i, f i Y)
    simp_rw [eq]
  · intro X hout
    simpa only [f,indicator] using (lt_of_not_ge hout : (∑ i, f i X) < 1/2)

end TetrominoDeposition.Shells.Interior
