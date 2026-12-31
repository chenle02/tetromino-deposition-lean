/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.BondLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

lemma pad_independent (h : Inputs μ P N M) (s t : Time) (k : ℕ) :
    IndepFun (afterPad N M k s t) (oldEdges s ∘ sampleScores N M) P := by
  have e : (oldEdges s ∘ Prod.snd) ∘ pastRecord s ∘ sampleRecord N M =
      oldEdges s ∘ sampleScores N M := by
    funext ω i
    simp only [comp_apply,pastRecord,sampleRecord,sampleScores,oldEdges,bond,past_score]
  rw [← e]
  exact (split_records h s).1.symm.comp ((padding_meas _ _).comp measurable_fst)
    ((old_meas s).comp measurable_snd)

lemma age_comparison (h : Inputs μ P N M) (s t : Time) (z : ℤ) :
    (∫ ω, changedEdges s t (sampleScores N M ω) z ∂P) ≤ sigma P N M s := by
  rw [changed_mean h s t z]
  apply average_bound (L:=192 * Real.exp 1 * t)
    (D:=changedEdges s t ∘ sampleScores N M) (E:=oldEdges s ∘ sampleScores N M)
    (fun i => ((bond_int h _ _ i).sub (bond_int h _ _ i)).abs) (changed_mean h s t)
    (fun _ _ => abs_nonneg _) (fun i => (bond_int h _ _ i).abs)
    (old_mean h s) (fun _ _ => abs_nonneg _)
  intro k
  obtain ⟨hi,he⟩ := afterPad_mean h k s t
  refine ⟨_,afterPad_meas h k s t,pad_independent h s t k,hi,he,?_⟩
  filter_upwards [search_event h.1] with ω hw
  exact age_interval hw.1 hw.2 (M ω) k s t

lemma sigma_diff (h : Inputs μ P N M) (s t : Time) :
    |sigma P N M (s+t) - sigma P N M t| ≤ sigma P N M s := by
  let X := sampleScores N M
  let w := moveWindow s (initialWindow t)
  let f ω := bond (X ω) (initialWindow (s+t)) 0 0
  let g ω := bond (X ω) w 0 0
  have hf : Integrable f P := bond_int h _ _ _
  have hg : Integrable g P := bond_int h _ _ _
  have he : (∫ ω, |g ω| ∂P) = sigma P N M t :=
    ((field_split h s).2.comp ((measurable_pi_apply 0).comp (old_meas t))).integral_eq
  rw [← he]
  change |(∫ ω, |f ω| ∂P) - _| ≤ _
  rw [← integral_sub hf.abs hg.abs]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (age_comparison h s t 0))
  exact integral_mono (hf.abs.sub hg.abs).abs (hf.sub hg).abs
    (fun _ => abs_abs_sub_abs_le _ _)

end TetrominoDeposition.Cell
