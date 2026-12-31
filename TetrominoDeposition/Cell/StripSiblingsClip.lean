/-
Le Chen. A clipped child ignores any disjoint sibling. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripSiblingsCuts
public import TetrominoDeposition.Cell.StripClipVersion
public import TetrominoDeposition.Cell.FixedUnderRefresh
public import TetrominoDeposition.Cell.KeepSections
public import TetrominoDeposition.Cell.StripRefreshLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripSiblings

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {t s h l b d : Time} {Φ : Catalogue → ℝ} {B : ℝ}

lemma projected (hc : MarkedClocks α ρ frames flags)
    (hb : t ≤ b) (he : b+l ≤ t+(h+l+d)) (sep : t+h+l ≤ b ∨ b+l ≤ t+h)
    (X : FilmL ρ) (B : ℝ) :
    let Y := centeredChild hc t h l d B X
    projectPiece hc b l Y = Y := by
  intro Y
  have hy : keepOne hc t h l d Y = Y := keep_centered hc t h l d B X
  rcases sep with hs|hs
  · rw [← add_assoc,← add_assoc] at he
    apply fixed_enclosed hc hs he
    have h₀ := keep_after hc t h l d Y
    rwa [hy] at h₀
  · apply fixed_enclosed hc hb hs
    have h₀ := keep_before hc t h l d Y
    rwa [hy] at h₀

lemma clip (hc : MarkedClocks α ρ frames flags) (hΦ : MemLp (Φ ∘ tape) 2 ρ)
    (hs : h+l ≤ s) (hb : t ≤ b) (he : b+l ≤ t+s) (sep : t+h+l ≤ b ∨ b+l ≤ t+h)
    (u : SlideList) {Z : Counts × Bits → ℝ}
    (hz : ∀ᵐ f ∂ρ, Z (frames f,flags f) = clippedChild ρ tape Φ t s h l B (tape f)) :
    unchanged ρ (refreshChild b l u) (fun f => Z (frames f,flags f)) := by
  obtain ⟨d,rfl⟩ := exists_add_of_le hs
  let X := hΦ.toLp _
  have hp : RecordModel ρ ρ id tape Φ X :=
    ⟨MeasurePreserving.id _, Eventually.of_forall fun _ => rfl, hΦ.coeFn_toLp⟩
  let Y := centeredChild hc t h l d B X
  have hy : ∀ᵐ f ∂ρ, Z (frames f,flags f) = Y f := by
    filter_upwards [hz,(hp.center hc t h l d B).value] with f hf hf'
    exact hf.trans hf'.symm
  have hw := (MeasurePreserving.id ρ).prod (winds_mp hc (undoSlides u))
  have hm := refresh_fixed hc (projected hc hb he sep X B)
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  unfold unchanged
  filter_upwards [hw.quasiMeasurePreserving.ae hm, hf.quasiMeasurePreserving.ae hy,
    (refreshChild_mp hc b l u).quasiMeasurePreserving.ae hy] with p h₁ h₂ h₃
  exact h₃.trans (h₁.trans h₂.symm)

end StripSiblings

end TetrominoDeposition.Cell
