/-
Le Chen. Summing the expected cost of a first crossing. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FirstOn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

variable {G : Finset ℝ} {A : G → Set Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {D : Set Ω} {C : ℝ}

lemma stop_sum (hm : ∀ p, NullMeasurableSet (firstOn A p) P)
    (hd : ∀ᵐ ω ∂P, ω ∈ D → ∃ p, ω ∈ firstOn A p)
    (hp : ∀ p, P.real (firstOn A p ∩ D) ≤ C * P.real (firstOn A p)) :
    P.real D ≤ C * P.real (⋃ p, A p) := by
  have hle : P.real D ≤ P.real (⋃ p, firstOn A p ∩ D) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hd] with ω h hω
    obtain ⟨p,hs⟩ := h hω
    exact mem_iUnion.mpr ⟨p,hs,hω⟩
  rw [← firstOn_sum P hm,Finset.mul_sum]
  exact hle.trans ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => hp p))

lemma stop_compare (hm : ∀ p, NullMeasurableSet (firstOn A p) P)
    (hp : ∀ p, P.real (firstOn A p ∩ Dᶜ) ≤ C * P.real (firstOn A p)) :
    P.real (⋃ p, A p) ≤ P.real D + C * P.real (⋃ p, A p) := by
  let U := ⋃ p, A p
  have hd : ∀ᵐ ω ∂P, ω ∈ U ∩ Dᶜ → ∃ p, ω ∈ firstOn A p := by
    refine Eventually.of_forall fun ω hω => mem_iUnion.mp ?_
    rw [firstOn_cover]
    exact hω.1
  have hc := stop_sum (C := C) hm hd (fun p =>
    (measureReal_mono (inter_subset_inter_right _ inter_subset_right)).trans (hp p))
  have hs : U ⊆ D ∪ U ∩ Dᶜ := fun ω hω => or_iff_not_imp_left.mpr fun hn => ⟨hω,hn⟩
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hc))

end Diagram

end TetrominoDeposition.Ages
