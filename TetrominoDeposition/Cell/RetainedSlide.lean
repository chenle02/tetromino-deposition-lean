/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SubdivideSlide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable (hc : MarkedClocks α ρ frames flags)

lemma refresh_slid (t s : Time) (z : ℤ) (f g : Film) :
    refresh t s (slide t s z f) g = refresh t s f g := by
  rw [refresh,slide_late,← attach_early t (slide _ _ _ _),slide_early,attach_early]
  rfl

lemma fixed_slide {X : FilmL ρ} (hx : projectPiece hc t s X = X) (z : ℤ) :
    ⇑X ∘ slide t s z =ᵐ[ρ] ⇑X := by
  have he := proj_ae hc t s X
  rw [hx] at he
  filter_upwards [he,(slide_mp hc t s z).quasiMeasurePreserving.ae he] with f hf hg
  exact hg.trans ((show pieceAvg ρ t s X (slide t s z f) = pieceAvg ρ t s X f by
    simp only [pieceAvg,refresh_slid]).trans hf.symm)

lemma slide_divide_rev (t s d : Time) (z : ℤ) (f : Film) :
    slide (t+s) d z (slide t s z f) = slide t (s+d) z f := by
  have hm : early s (late t (slide t s z f)) = roll z (early s (late t f)) :=
    slide_middle _ _ _ _
  have hd : slide (t+s) d z (slide t s z f) =
      attachFilm (t+s) (slide t s z f) (turnEarly d z (late (t+s) (slide t s z f))) := rfl
  rw [hd,slide_late,attach_refine,← attach_early t (slide _ _ _ _),slide_early,
    attach_early,← attach_early s (late _ _),hm,roll_early,attach_early]
  rw [slide_divide,show slide (t+s) d z f =
    attachFilm t f (attachFilm s (late t f) (turnEarly d z (late (t+s) f))) from
      attach_refine _ _ _ _,slide_attach]

lemma retained_slide {X : FilmL ρ} (hx : keepOne hc t h l d X = X) (z : ℤ) :
    ⇑X ∘ slide t (h+l+d) z =ᵐ[ρ] ⇑X ∘ slide (t+h) l z := by
  have h₁ := keep_before hc t h l d X
  have h₂ := keep_after hc t h l d X
  rw [hx] at h₁ h₂
  rw [add_assoc t h l] at h₂
  have ha := slide_mp hc (t+h) l z
  have hb := slide_mp hc t (h+l) z
  filter_upwards [ha.quasiMeasurePreserving.ae (fixed_slide hc h₁ z),
    hb.quasiMeasurePreserving.ae (fixed_slide hc h₂ z)] with f hf hg
  simp only [Function.comp_apply] at hf hg ⊢
  rw [← slide_divide_rev,hg,slide_divide,hf]

end Chord

end TetrominoDeposition.Cell
