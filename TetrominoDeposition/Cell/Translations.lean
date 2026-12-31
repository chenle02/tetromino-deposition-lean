module

public import TetrominoDeposition.Cell.Sites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {P : Measure S} {Q : Measure T}
  {N : S → Counts} {M : T → Counts} {B : S → Bits} {D : T → Bits} {α : unitInterval}

def bitShift (d : ℤ) (p : ℤ × ℕ) := (p.1+d, p.2)

lemma bitShift_inj (d : ℤ) : Injective (bitShift d) := by
  rintro ⟨x,k⟩ ⟨y,l⟩
  simp [bitShift]

lemma shifted_inputs (h : MarkedClocks α P N B) (d : ℤ) :
    MarkedClocks α P (fun ω => shift d (N ω)) (fun ω => B ω ∘ bitShift d) := by
  obtain ⟨⟨hm, hr, hi, hj, hl⟩, hb, hn, hu, hv⟩ := h
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have hg : Measurable (fun b : Bits => b ∘ bitShift d) :=
    Measurable.of_eval fun p => measurable_pi_apply (bitShift d p)
  exact ⟨⟨hf.comp hm, hr.mono fun ω hw i => hw (i+d),
      hi.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel), fun i => hj (i+d),
      fun i => hl (i+d)⟩, hg.comp hb, hn.comp hf hg, hu.precomp (bitShift_inj d),
      fun p => hv (bitShift d p)⟩

lemma input_law [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hn : MarkedClocks α P N B) (hm : MarkedClocks α Q M D) :
    IdentDistrib (fun ω => (N ω, B ω)) (fun ω => (M ω, D ω)) P Q := by
  obtain ⟨hN,hB,hNB,hBi,hBl⟩ := hn
  obtain ⟨hM,hD,hMD,hDi,hDl⟩ := hm
  have c : IdentDistrib N M P Q := independent_family hN.2.2.1 hM.2.2.1
    (fun _ => hN.1.eval) (fun _ => hM.1.eval) fun i => site_law hN hM i i
  have b : IdentDistrib B D P Q := independent_family hBi hDi
    (fun _ => hB.eval) (fun _ => hD.eval) fun i => (hBl i).map_eq.trans (hDl i).map_eq.symm
  refine ⟨(hN.1.prodMk hB).aemeasurable, (hM.1.prodMk hD).aemeasurable, ?_⟩
  rw [hNB.map_prod_eq_prod_map_map hN.1.aemeasurable hB.aemeasurable,
    hMD.map_prod_eq_prod_map_map hM.1.aemeasurable hD.aemeasurable, c.map_eq, b.map_eq]

end TetrominoDeposition.Cell
