/-
Le Chen. Independence, pointwise invariance and the exact split at a face. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FirstPass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open Graphical (Counts)

lemma split_at_face {U : Readers} {D : ℝ} (hv : ∀ I j, Measurable (value U D I j))
    (ρ Z h : ℝ) (j : ℕ) :
    (∀ I, MeasurableSet (test U ρ Z D I j)) ∧
    MeasurableSet (inside U ρ Z D h j) ∧ MeasurableSet (outside U ρ Z D h j) ∧
    MeasurableSet (good U ρ Z D j) ∧
    good U ρ Z D j = inside U ρ Z D h j ∩ outside U ρ Z D h j := by
  have ht (I : Band) : MeasurableSet (test U ρ Z D I j) :=
    measurableSet_le (hv I j) measurable_const
  have hm (P : Band → Prop) :
      MeasurableSet {z | ∀ I, P I → z ∈ test U ρ Z D I j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun I => MeasurableSet.iInter fun _ => ht I
  refine ⟨ht, hm _, hm _, ?_, ?_⟩
  · unfold good
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter ht
  · ext z
    refine ⟨fun hz => ⟨fun I _ => hz I, fun I _ => hz I⟩,fun hz I => ?_⟩
    exact (le_or_gt (outer I) (h * radius j)).elim (hz.1 I) (hz.2 I)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

theorem reader_local (h : MarkedClocks α P N B) {S v F ε C m E}
    (he : Supplied (P.map (Cell.stored N B)) S v F ε C m E) :
    LocalTests S.B (pairLaw (P.map (Cell.stored N B))) (reader S.B E) := by
  have hv (D : ℝ) (I : Band) (j : ℕ) : Measurable (value (reader S.B E) D I j) :=
    (reader_meas he D I j).comp (band_meas I)
  refine ⟨fun D _ => reader_meas he D,fun D _ => hv D, ?_, ?_,
    fun D _ I j l _ => reader_invariant _ _ D I j l,?_,fun D _ => split_at_face (hv D)⟩
  · intro D _ I j z
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · intro D _ I z a b hab
    exact le_rfl
  · intro D _
    exact (bands_independent h).comp (fun I x j => reader S.B E D I j x)
      (fun I => Measurable.of_eval (reader_meas he D I))

end TetrominoDeposition.Shells.Variables
