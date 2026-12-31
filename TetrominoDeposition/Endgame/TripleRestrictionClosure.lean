/-
Le Chen. Remove the restrictions for the middle and fresh observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleRestrictionUnits
public import TetrominoDeposition.Endgame.TripleAssemblyIdentification

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

namespace Triple

/-- Read the unrestricted increment and both middle endpoints on M. -/
lemma middle_cov_map (r : ℕ) (M : Measure MiddleSample) :
    covariance (fun x : Middle → ℝ => x .gainTwo - x .gainZero)
      (fun x => ((x .walkPlus + x .gainPlus - x .gainZero) -
        (x .walkMinus + x .gainMinus - x .gainZero)) ^ 2)
      (M.map (readMiddle r)) = middleCov r M := by
  have h (i : Middle) : Measurable (fun x : Middle → ℝ => x i) := measurable_pi_apply i
  have hg : Measurable (fun x : Middle → ℝ => x .gainTwo - x .gainZero) :=
    (h .gainTwo).sub (h .gainZero)
  have hy : Measurable (fun x : Middle → ℝ => ((x .walkPlus + x .gainPlus - x .gainZero) -
      (x .walkMinus + x .gainMinus - x .gainZero)) ^ 2) :=
    ((((h .walkPlus).add (h .gainPlus)).sub (h .gainZero)).sub
      (((h .walkMinus).add (h .gainMinus)).sub (h .gainZero))).pow_const (2 : ℕ)
  rw [covariance_map_fun hg.aestronglyMeasurable hy.aestronglyMeasurable
    (measurable_readMiddle r).aemeasurable]
  rfl

/-- The two fresh endpoints are read without any first-interval gains. -/
lemma fresh_cov_map (r : ℕ) (F : Measure FreshSample) :
    covariance (fun x : Fresh → ℝ => x .gain)
      (fun x => (x .walkPlus - x .walkMinus) ^ 2)
      (F.map (readFresh r)) = freshCov r F := by
  have h (i : Fresh) : Measurable (fun x : Fresh → ℝ => x i) := measurable_pi_apply i
  have hy : Measurable (fun x : Fresh → ℝ => (x .walkPlus - x .walkMinus) ^ 2) :=
    ((h .walkPlus).sub (h .walkMinus)).pow_const (2 : ℕ)
  rw [covariance_map_fun (h .gain).aestronglyMeasurable hy.aestronglyMeasurable
    (measurable_readFresh r).aemeasurable]
  rfl

end Triple

open Triple

/-- The unit-scale moments and the two covariance errors on the common samples. -/
theorem tripleRestriction : TripleRestriction := by
  intro b ε he hs hn M _ F _ r ω ω' P Q U V hg ht hl
  obtain ⟨hb, hw, _⟩ := scale_bounds he hs
  obtain ⟨h₀, hplus, hminus, h₂, hf⟩ := hg
  obtain ⟨hp, hm, hp', hm'⟩ := ht
  have hz := h₀.growth hb
  refine ⟨hl.unit, ?_, ?_⟩
  · have hM := restriction_of_growth (μ := ω) (U := U)
      (l := fun x : Middle → ℝ => x .loss) he hs hn
      ((h₂.growth hb).sub hz)
      (((hp.growth hw).add (hplus.growth hb)).sub hz)
      (((hm.growth hw).add (hminus.growth hb)).sub hz)
      (fun L hL => ⟨measurable_pi_apply _, (hl L hL).1⟩)
      (fun n => middle_cov_map (r n) (M n))
    exact hM
  · have hF := restriction_of_growth (μ := ω') (U := V)
      (l := fun x : Fresh → ℝ => x .loss) he hs hn
      (hf.growth hb) (hp'.growth hw) (hm'.growth hw)
      (fun L hL => ⟨measurable_pi_apply _, (hl L hL).2⟩)
      (fun n => fresh_cov_map (r n) (F n))
    exact hF

end TetrominoDeposition.Endgame
