/-
Le Chen. Square and fourth moments on the single-child sections. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {v : SlideList} {l : Time} {B : ℝ} {W : ℕ} {Z : Counts × Bits → ℝ}

lemma catalogue (hc : MarkedClocks α ρ frames flags) (hW : 0 < W) (hB : 0 ≤ B)
    {U : Catalogue → ℝ} (hu : Measurable U) (hb : ∀ᵐ x ∂ρ.map tape, |U x| ≤ 2*B)
    (L : ℕ) :
    bounds (ρ.map tape) (stripDiff (ρ.map tape) W (stripAverage W L U)) B L := by
  have hμ : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  rw [← record_tape] at hb hμ ⊢
  obtain ⟨hm,_,_,_,_,h₂,h₄,_⟩ := stripSquares α Film ρ frames flags hc W L B U hW hB hu hb
  exact ⟨fun i => ⟨stripDiff_meas _ _ hm i,h₂ i⟩,fun J => (h₄ J).2⟩

lemma moments (hc : MarkedClocks α ρ frames flags) (a : Time) (hv : endsBy v l)
    (hW : 0 < W) (hB : 0 ≤ B) (hm : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B) (L : ℕ) :
    let D := filmDiff ρ a l v W L Z
    (∀ i, Measurable (D i)) ∧
    ∀ᵐ f ∂ρ, bounds ρ (fun i g => D i (refreshChild a l v f g)) B L := by
  intro D
  have hh := stripReadback a l v hv α ρ hc W L B Z hW hB hm hb
  refine ⟨fun i => (hh.2.2 i).1,?_⟩
  filter_upwards [hh.2.1] with f hf
  let U := Z ∘ readChild a l v f
  have hu : Measurable U := (hm.comp (readChild_meas a l v)).comp measurable_prodMk_left
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas,rfl⟩
  have he : (fun i g => D i (refreshChild a l v f g)) =
      fun i => stripDiff (ρ.map tape) W (stripAverage W L U) i ∘ tape :=
    funext fun i => funext fun g => (hh.2.2 i).2.1 f g
  rw [he]
  exact pull (catalogue hc hW hB hu hf.1 L) ht

end StripSiblings

end TetrominoDeposition.Cell
