/-
Le Chen. Averaging over two consecutive finite words. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.UnitSpeed
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

def avg (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ)
    (f : List (Letter L) → ℝ) := ∫ u, f (List.ofFn u) ∂wordLaw L μ n

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma avg_prefix (h : IID P (letterLaw L μ) Z) (n : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ n f = ∫ ω, f ((List.range n).map (Z ω)) ∂P := by
  simp_rw [prefix_list]
  exact ((h.prefix_law n).integral_comp
    (measurable_of_countable (fun u : Fin n → Letter L => f (List.ofFn u))).aestronglyMeasurable).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma avg_fits (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    ∀ᵐ u ∂wordLaw L μ n, Fits (List.ofFn u) := by
  refine ((h.prefix_law n).ae_iff (p := fun u => Fits (List.ofFn u))
    (measurable_of_countable _)).mp ?_
  filter_upwards [h.fits_ae ha] with ω hw
  simpa only [prefix_list] using hw n

omit [IsProbabilityMeasure P] in
lemma avg_add (h : IID P (letterLaw L μ) Z) (m n : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ (m+n) f = avg L μ m (fun u => avg L μ n (fun v => f (u ++ v))) := by
  let F := fun p : (Fin m → Letter L) × (Fin n → Letter L) =>
    f (List.ofFn p.1 ++ List.ofFn p.2)
  have hi : Integrable F ((wordLaw L μ m).prod (wordLaw L μ n)) := Integrable.of_finite
  rw [avg_prefix h]
  simpa only [blocks_list,F,comp_def,avg] using
    ((h.blocks_law m n).integral_comp hi.aestronglyMeasurable).trans (integral_prod F hi)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma avg_one (h : IID P (letterLaw L μ) Z) (f : List (Letter L) → ℝ) :
    avg L μ 1 f = ∫ a, f [a] ∂letterLaw L μ := by
  rw [avg_prefix h]
  have eq := (h.2.2 0).integral_comp
    (measurable_of_countable (fun a => f [a])).aestronglyMeasurable
  simpa [List.range_succ,comp_def] using eq

omit [IsProbabilityMeasure P] in
lemma avg_mono (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    {m : ℕ} {f g : List (Letter L) → ℝ} (he : ∀ w, Fits w → f w ≤ g w) :
    avg L μ m f ≤ avg L μ m g := by
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [avg_fits ha h m] with u hu using he _ hu

end TetrominoDeposition.Ring
