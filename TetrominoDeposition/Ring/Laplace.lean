/-
Le Chen. Concatenating two independent blocks of fixed size. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.UnitSpeed
public import TetrominoDeposition.Ring.LaplaceLimit
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {Z : Ω → ℕ → Letter L}

def laplace (L : ℕ) [NeZero L] (μ : Measure Mark) (θ : ℝ)
    (f : Surface L → ℝ) (m : ℕ) : ℝ :=
  ∫ u, Real.exp (θ * f (run (List.ofFn u) 0)) ∂wordLaw L μ m

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma laplace_eq (h : IID P (letterLaw L μ) Z) (θ : ℝ) (f : Surface L → ℝ) (n : ℕ) :
    mgf (fun ω => f (height (Z ω) n)) P θ = laplace L μ θ f n :=
  prefix_integral h n (fun p => Real.exp (θ * f p))

omit [IsProbabilityMeasure P] in
lemma blocks_integral (h : IID P (letterLaw L μ) Z) (m n : ℕ) (f : Surface L → ℝ) :
    (∫ ω, f (height (Z ω) (m+n)) ∂P) =
      ∫ v, ∫ u, f (run (List.ofFn v) (run (List.ofFn u) 0))
        ∂wordLaw L μ m ∂wordLaw L μ n := by
  let F := fun p : (Fin m → Letter L) × (Fin n → Letter L) =>
    f (run (List.ofFn p.2) (run (List.ofFn p.1) 0))
  have hi : Integrable F ((wordLaw L μ m).prod (wordLaw L μ n)) := Integrable.of_finite
  simpa only [height,blocks_list,run_append,F,comp_def] using
    ((h.blocks_law m n).integral_comp hi.aestronglyMeasurable).trans (integral_prod_symm F hi)

/-- Work with a fixed suffix. The prefix observable may be chosen
after seeing the suffix, provided its Laplace transform is unchanged. -/
lemma laplace_join {m : ℕ} {θ : ℝ} (hθ : θ < 0) (f g : Surface L → ℝ)
    {w : List (Letter L)} (hb : ∀ p, g p + f (run w 0) ≤ f (run w p))
    (he : laplace L μ θ g m = laplace L μ θ f m) :
    (∫ u, Real.exp (θ * f (run w (run (List.ofFn u) 0))) ∂wordLaw L μ m) ≤
      laplace L μ θ f m * Real.exp (θ * f (run w 0)) := by
  rw [← he,laplace,← integral_mul_const]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun u => ?_
  rw [← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hb _) hθ.le)

omit [IsProbabilityMeasure P] in
lemma laplace_submul (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (f : Surface L → ℝ) (θ : ℝ) (hθ : θ < 0)
    (hb : ∀ (m : ℕ) (w : List (Letter L)), Fits w → ∃ g : Surface L → ℝ,
      (∀ p, g p + f (run w 0) ≤ f (run w p)) ∧ laplace L μ θ g m = laplace L μ θ f m) :
    Submultiplicative (fun n => mgf (fun ω => f (height (Z ω) n)) P θ) := by
  intro m n
  have hf : ∀ᵐ v ∂wordLaw L μ n, Fits (List.ofFn v) := by
    refine ((h.prefix_law n).ae_iff (p := fun v => Fits (List.ofFn v))
      (measurable_of_countable _)).mp ?_
    filter_upwards [h.fits_ae ha] with ω hw
    simpa only [prefix_list] using hw n
  dsimp only
  rw [laplace_eq h θ f m,laplace_eq h θ f n]
  refine (blocks_integral h m n (fun p => Real.exp (θ * f p))).trans_le ?_
  conv_rhs => rhs; unfold laplace
  rw [← integral_const_mul]
  refine integral_mono_ae Integrable.of_finite Integrable.of_finite ?_
  filter_upwards [hf] with v hv
  obtain ⟨g,hg,eg⟩ := hb m _ hv
  exact laplace_join hθ f g hg eg

end TetrominoDeposition.Ring
