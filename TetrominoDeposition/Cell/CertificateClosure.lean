module

public import TetrominoDeposition.Cell.TupleComparison

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

/-- Compare the union over one prescribed family on both sides.
The independent experiment gives a product bound if each position
forces its designated event. -/
theorem certificateComparison : CertificateComparison := by
  intro ι κ _ _ X _ _ _ _ μ _ up A hs P old
  refine ⟨compare_tuples μ up hs,force_each μ up hs,?_⟩
  intro F hf
  simpa only [Finset.prod_const,Finset.card_univ] using
    force_each μ up hs (fun _ => F) hf

end TetrominoDeposition.Cell
