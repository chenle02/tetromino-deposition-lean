/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.FirstSiteTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma delivery_site (hc : MarkedClocks α P N M) (ht : t ≤ s) (A : ℤ → Prop)
    (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    ∃ J : Ω → ℤ, IndepFun J (atCut t ∘ recordOf N (marks ∘ M)) P ∧ Measurable J ∧
      ∀ᵐ ω ∂P, delivers (N ω) (marks (M ω)) t s y A V c → A (J ω) ∧
        ∃ k ∈ weightsAt (N ω) (marks (M ω)) t s (J ω) y, c ≤ (k:ℝ) + V (J ω) := by
  let Q := fun z : ℤ => {r : Catalogue | A z} ∩ connectsAt (s-t) z y (c-V z)
  have hQ (z : ℤ) : MeasurableSet (Q z) := (test_const (A z)).inter (connects_meas _ _ _ _)
  obtain ⟨F,hF,hf⟩ := choose_test_site Q hQ
  have hi := cell_inputs hc
  let R := resumeAt t ∘ recordOf N (marks ∘ M)
  refine ⟨F ∘ R,(cut_inputs hi t).1.symm.comp hF measurable_id,
    hF.comp ((resume_meas t).comp (record_meas hi)),?_⟩
  filter_upwards [search_event hc.1] with ω hω
  have eq (z : ℤ) : R ω ∈ Q z ↔ A z ∧
      ∃ k ∈ weightsAt (N ω) (marks (M ω)) t s z y, c ≤ (k:ℝ)+V z := by
    simp only [Q,mem_inter_iff,mem_ofPred_eq,R,comp_apply,recordOf,connects_after hω.1,
      add_tsub_cancel_of_le ht,sub_le_iff_le_add]
  rintro ⟨z,hz⟩
  exact (eq _).mp (hf (R ω) ⟨z,(eq z).mpr hz⟩)

end Chord

end TetrominoDeposition.Cell
