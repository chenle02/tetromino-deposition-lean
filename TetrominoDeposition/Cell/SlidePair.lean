/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedSlide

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

def translateL (hc : MarkedClocks α ρ frames flags) (t s : Time) (z : ℤ) (X : FilmL ρ) :=
  ((Lp.memLp X).comp_measurePreserving (slide_mp hc t s z)).toLp _

lemma translate_ae (t s : Time) (z : ℤ) (X : FilmL ρ) :
    ⇑(translateL hc t s z X) =ᵐ[ρ] ⇑X ∘ slide t s z := MemLp.coeFn_toLp _

lemma translate_pair (X : FilmL ρ) {Y : FilmL ρ} (hy : keepOne hc t h l d Y = Y) (z : ℤ) :
    inner ℝ (translateL hc t (h+l+d) z X) Y =
      inner ℝ X (translateL hc (t+h) l (-z) Y) := by
  let s := h+l+d
  have hi : Integrable (fun f => X f*translateL hc (t+h) l (-z) Y f) ρ :=
    (Lp.memLp X).integrable_mul (Lp.memLp _)
  have hm := slide_mp hc t s z
  rw [film_inner,film_inner]
  refine Eq.trans ?_ (ramp_pull hm hi.aemeasurable).integral_eq
  apply integral_congr_ae
  have he := (translate_ae hc (t+h) l (-z) Y).trans (retained_slide hc hy (-z)).symm
  filter_upwards [translate_ae hc t s z X,hm.quasiMeasurePreserving.ae he] with f hf hg
  exact congrArg₂ (· * ·) hf (hg.trans (congrArg (fun v => Y v)
    (slide_inverse t s z f))).symm

end Chord

end TetrominoDeposition.Cell
