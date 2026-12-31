/-
Le Chen. Condition on countably many pairs of outside observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExteriorLaw
public import TetrominoDeposition.Shells.Selected.PatchLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (Data)
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

lemma exterior_test (D : Data Ω) : ExteriorTest D.μ := by
  intro ι κ _ _ a b c d δ ha hb hc hδ L R E hl hr he
  let A (p : ι × κ) := L p.1 ∩ R p.2
  let F (p : ι × κ) := A p ∩ E p.1 p.2
  have hm (p) : MeasurableSet (A p) := (hl.1 _).1.inter (hr.1 _).1
  have hs : (∑' p, D.μ (A p)) ≤ 1 := by
    rw [← measure_univ (μ := D.μ)]
    refine Selected.patch_tsum (g := D.read) (M := D.law) ⟨D.meas,rfl⟩
      univ MeasurableSet.univ A hm (fun _ => subset_univ _) ?_
    filter_upwards [D.support] with ω hω p q hp hq
    exact Prod.ext (hl.2 _ hω.1 _ _ hp.1 hq.1) (hr.2 _ hω.1 _ _ hp.2 hq.2)
  have hf (p) : D.μ (F p) ≤ D.μ (A p) * ENNReal.ofReal δ := by
    unfold F A
    rw [exterior_law D.clocks ha hb hc (hl.1 _) (hr.1 _) (he _ _).1]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mpr (he _ _).2) bot_le
  have hu : (⋃ i, ⋃ j, L i ∩ R j ∩ E i j) = ⋃ p, F p := by
    ext X
    simp only [mem_iUnion,Prod.exists,F,A]
  rw [hu,measureReal_def]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).mp
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hf).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hs bot_le).trans_eq (one_mul _)

end TetrominoDeposition.Shells.Interior
