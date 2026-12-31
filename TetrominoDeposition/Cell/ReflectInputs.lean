/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ReflectScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

def spatialBit (p : ℤ × ℕ) : ℤ × ℕ := (-p.1,p.2)

omit [IsProbabilityMeasure P] in
lemma reflect_inputs (h : MarkedClocks α P N B) :
    MarkedClocks α P (reflectCounts ∘ N) (reflectBits ∘ B) := by
  obtain ⟨⟨hm, hr, hi, hj, hl⟩, hb, hn, hu, hv⟩ := h
  have hf : Measurable reflectCounts :=
    Measurable.of_eval fun i => measurable_pi_apply (-i)
  have hg : Measurable reflectBits :=
    Measurable.of_eval fun p => measurable_pi_apply (spatialBit p)
  have hp : Injective spatialBit := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    simp [spatialBit]
  exact ⟨⟨hf.comp hm,hr.mono (fun _ hω i => hω (-i)),
      hi.precomp (g := fun i => -i) neg_injective,fun i => hj (-i),fun i => hl (-i)⟩,
    hg.comp hb,hn.comp hf hg,hu.precomp hp,fun p => hv (spatialBit p)⟩

lemma spatial_record_law (h : MarkedClocks α P N B) :
    IdentDistrib (fun ω => (reflectCounts (N ω),reflectBits (B ω)))
      (fun ω => (N ω,B ω)) P P :=
  input_law (reflect_inputs h) h

lemma one_cell_field (h : MarkedClocks α P N B) :
    IdentDistrib (fun ω => scores (reflectCounts (N ω)) (marks (reflectBits (B ω))))
      (fun ω => scores (N ω) (marks (B ω))) P P := by
  have hr := spatial_record_law h
  have he := hr.comp (scores_meas.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd)))
  have h₁ := search_event (N:=reflectCounts ∘ N) (P:=P) (reflect_inputs h).1
  have h₂ := search_event (N:=N) (P:=P) h.1
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq he.aemeasurable_fst ?_).symm
    (he.trans (IdentDistrib.of_ae_eq he.aemeasurable_snd ?_))
  · exact h₁.mono fun _ hw => scores_eq hw.1 hw.2 _
  · exact h₂.mono fun _ hw => scores_eq hw.1 hw.2 _

end TetrominoDeposition.Cell
