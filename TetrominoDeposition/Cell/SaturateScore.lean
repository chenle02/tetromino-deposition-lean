/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FixedUnderRefresh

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

def trimScore (B x : ℝ) := min B (max (-B) x)

lemma trim_bound (B x : ℝ) : |trimScore B x| ≤ |B| := by
  have h := le_abs_self B
  have h' := neg_le_abs B
  exact abs_le.mpr ⟨le_min (by linarith) ((show -|B| ≤ -B by linarith).trans (le_max_left _ _)),
    le_trans (min_le_left _ _) h⟩

lemma trim_shrink (hb : 0 ≤ B) (x : ℝ) : |trimScore B x| ≤ |x| := by
  exact abs_le.mpr ⟨le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hb)
    ((neg_abs_le x).trans (le_max_right _ _)),
    (min_le_right _ _).trans (max_le ((neg_nonpos.mpr hb).trans (abs_nonneg x))
      (le_abs_self x))⟩

lemma trim_meas (B : ℝ) : Measurable (trimScore B) :=
  (continuous_const.min (continuous_const.max continuous_id)).measurable

lemma trim_two (B : ℝ) (X : FilmL ρ) : MemLp (trimScore B ∘ ⇑X) 2 ρ := by
  refine MemLp.of_bound ?_ |B| ?_
  · exact ((trim_meas B).comp_aemeasurable (Lp.memLp X).aemeasurable).aestronglyMeasurable
  exact Eventually.of_forall fun f => by rw [Real.norm_eq_abs]; exact trim_bound _ _

def trimL (B : ℝ) (X : FilmL ρ) : FilmL ρ := (trim_two B X).toLp _

lemma trim_ae (B : ℝ) (X : FilmL ρ) :
    ⇑(trimL B X) =ᵐ[ρ] trimScore B ∘ ⇑X := MemLp.coeFn_toLp _

lemma trim_contract (hb : 0 ≤ B) (X : FilmL ρ) : ‖trimL B X‖^2 ≤ ‖X‖^2 := by
  rw [film_square,film_square]
  refine integral_mono_ae (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq ?_
  filter_upwards [trim_ae B X] with f hf
  rw [hf]
  exact sq_le_sq.mpr (trim_shrink hb _)

end Chord

end TetrominoDeposition.Cell
