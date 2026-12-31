/-
Le Chen. Pass the envelope to the product and project the shift costs back. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesLevels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma product_usable (hc : MarkedClocks α ρ frames flags)
    {h : TailParameters} {a q : ℝ} (hk : h.K ∈ usable ρ frames flags h a q) :
    h.K ∈ usable (ρ.prod ρ) (frames ∘ Prod.fst) (flags ∘ Prod.fst) h a q := by
  have hc' := pull_marked hc (measurePreserving_fst (ν:=ρ))
  refine ⟨hk.1,?_⟩
  intro t ht b hb z x hx
  have he := hk.2 t ht b hb z x hx
  unfold scoreError at he ⊢
  rw [velocity_model hc' hc]
  have hm : MeasurableSet {y : ℝ | x < |y - t * velocity ρ frames (marks ∘ flags) b|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (congrArg ENNReal.toReal ((gain_equiv hc' hc t b z).measure_mem_eq hm)).trans_le he

lemma shift (hc : MarkedClocks α ρ frames flags) (T s : Time) (u : ℝ)
    (k : ℤ) (b : Bool) (m z q : ℝ) (j : ℕ) :
    let G := rampTail b m z q ∘ recordScore T u
    let X := G ∘ tape
    let L := fun i : ℕ => G ∘ slideRecord ((i:Time)*s) s k ∘ tape
    (∑ i ∈ Finset.range j, ∫ p : Film × Film, (X p.1 - L i p.1)^2 ∂ρ.prod ρ) =
    (∑ i ∈ Finset.range j, ∫ f, (X f - L i f)^2 ∂ρ) := by
  intro G X L
  apply Finset.sum_congr rfl
  intro i _
  have h := translate_projection hc (MeasurePreserving.id ρ)
    (D:=tape) (.of_forall fun _ => rfl) ((i:Time)*s) s T u k
  have hm := h.comp (ramp_meas b m z q)
  have ha : AEMeasurable (fun f => (X f - L i f)^2) ρ :=
    (hm.aemeasurable_snd.sub hm.aemeasurable_fst).pow_const 2
  exact (film_law_of_mp measurePreserving_fst ha).integral_eq

end StripChoices

end TetrominoDeposition.Cell
