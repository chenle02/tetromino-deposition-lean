/-
Le Chen. Proof of `FractionLimits`, step 5: on a fixed grid the increments of the noise and the
reward converge jointly in law as the fraction converges in [0,1].
-/
module

public import TetrominoDeposition.Mix.Frac.Noise
public import TetrominoDeposition.Mix.Frac.Grid
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace TetrominoDeposition.Mix.Frac

open Graphical (Counts Time)

section one

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℝ} {N : Ω → Counts}
  {W : Ω → Noise} {σ : ℕ → Time}

lemma step_meas (h : StickyNoise P N W) (σ : ℕ → Time) (p : ℤ × ℕ) :
    Measurable fun ω => step σ (W ω) p := by
  have hv (i : ℤ) (t : Time) : Measurable fun ω => W ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp h.measurable)
  exact (hv _ _).sub (hv _ _)

/-- The increments over all cells of a grid are independent. -/
lemma step_indep [IsProbabilityMeasure P] (h : StickyNoise P N W) (hσ : Monotone σ) :
    iIndepFun (fun p ω => step σ (W ω) p) P := by
  let X : ℤ → ℕ → Ω → ℝ := fun j m ω => W ω j (σ (m+1)) - W ω j (σ m)
  have hv (i : ℤ) (t : Time) : Measurable fun ω => W ω i t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp h.measurable)
  have hX : iIndepFun (fun (p : ℤ × ℕ) ω => X p.1 p.2 ω) P := by
    refine iIndepFun_uncurry' (fun j m => (hv j _).sub (hv j _)) ?_
      fun j => (h.increments j).nat hσ
    exact h.sites.comp (fun _ (f : Time → ℝ) m => f (σ (m+1)) - f (σ m)) fun _ =>
      Measurable.of_eval fun m => (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact hX

/-- The joint law of the increments over finitely many cells is a product. -/
lemma step_pi [IsProbabilityMeasure P] (h : StickyNoise P N W) (hσ : Monotone σ)
    (S : Finset (ℤ × ℕ)) :
    P.map (fun ω (p : S) => step σ (W ω) p) =
      Measure.pi fun p : S => P.map fun ω => step σ (W ω) p :=
  ((step_indep h hσ).precomp (g := fun p : S => (p : ℤ × ℕ))
    Subtype.val_injective).map_fun_eq_pi_map fun p => (step_meas h σ p).aemeasurable

/-- The law of one increment. -/
def stepLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : Ω → Counts} {W : Ω → Noise} (h : StickyNoise P N W) (σ : ℕ → Time) (p : ℤ × ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨P.map fun ω => step σ (W ω) p,
    (Measure.isProbabilityMeasure_map_iff (step_meas h σ p).aemeasurable).mpr inferInstance⟩

lemma stepLaw_char [IsProbabilityMeasure P] (h : MixNoise a P N W) (hσ : Monotone σ)
    (p : ℤ × ℕ) (θ : ℝ) : charFun (stepLaw P h.toStickyNoise σ p : Measure ℝ) θ =
      Complex.exp (((σ (p.2+1) : ℝ) - σ p.2 : ℝ) * exponent a θ) :=
  h.char p.1 _ _ (hσ p.2.le_succ) θ

/-- The joint law of a fixed reward and the increments, read as a product of laws. -/
lemma gridLaw_integral [IsProbabilityMeasure P] (h : StickyNoise P N W) (hσ : Monotone σ)
    (S : Finset (ℤ × ℕ)) {g : ℝ × (S → ℝ) → ℝ} (hg : Continuous g) (r : ℝ) :
    ∫ x, g x ∂(((diracProba r).prod (ProbabilityMeasure.pi fun p : S => stepLaw P h σ p) :
      ProbabilityMeasure (ℝ × (S → ℝ))) : Measure (ℝ × (S → ℝ))) =
      ∫ ω, g (r, fun p => step σ (W ω) p) ∂P := by
  have hm : Measurable fun ω (p : S) => step σ (W ω) p :=
    Measurable.of_eval fun p => step_meas h σ p
  have hm' : Measurable fun ω => (r, fun p : S => step σ (W ω) p) := measurable_const.prodMk hm
  have e : (((diracProba r).prod (ProbabilityMeasure.pi fun p : S => stepLaw P h σ p) :
      ProbabilityMeasure (ℝ × (S → ℝ))) : Measure (ℝ × (S → ℝ))) =
      P.map fun ω => (r, fun p : S => step σ (W ω) p) := by
    change (Measure.dirac r).prod (Measure.pi fun p : S => P.map fun ω => step σ (W ω) p) = _
    rw [← step_pi h hσ S, Measure.dirac_prod, Measure.map_map (by fun_prop) hm]
    rfl
  rw [e, integral_map hm'.aemeasurable hg.aestronglyMeasurable]

end one

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {N : ∀ k, Ω k → Counts} {W : ∀ k, Ω k → Noise} {a : ℕ → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {N' : Ω' → Counts}
  {W' : Ω' → Noise} {b : ℝ} {σ : ℕ → Time}

/-- One increment converges in law. -/
lemma step_tendsto (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (hab : Tendsto a atTop (𝓝 b))
    (h : ∀ k, MixNoise (a k) (P k) (N k) (W k)) (h' : MixNoise b Q N' W') (hσ : Monotone σ)
    (p : ℤ × ℕ) :
    Tendsto (fun k => stepLaw (P k) (h k).toStickyNoise σ p) atTop
      (𝓝 (stepLaw Q h'.toStickyNoise σ p)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => ?_
  simp only [stepLaw_char (h _) hσ, stepLaw_char h' hσ]
  exact (Complex.continuous_exp.tendsto _).comp ((exponent_tendsto h0 h1 hab θ).const_mul _)

/-- Reward and increments over finitely many cells converge jointly. -/
theorem grid_limit (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) (hab : Tendsto a atTop (𝓝 b))
    (h : ∀ k, MixNoise (a k) (P k) (N k) (W k)) (h' : MixNoise b Q N' W') (hσ : Monotone σ)
    (S : Finset (ℤ × ℕ)) {g : ℝ × (S → ℝ) → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun k => ∫ ω, g (√(a k), fun p => step σ (W k ω) p) ∂P k) atTop
      (𝓝 (∫ ω, g (√b, fun p => step σ (W' ω) p) ∂Q)) := by
  have lim : Tendsto (fun k => (diracProba √(a k)).prod
      (ProbabilityMeasure.pi fun p : S => stepLaw (P k) (h k).toStickyNoise σ p)) atTop
      (𝓝 ((diracProba √b).prod
        (ProbabilityMeasure.pi fun p : S => stepLaw Q h'.toStickyNoise σ p))) := by
    refine (ProbabilityMeasure.continuous_prod.tendsto _).comp (Tendsto.prodMk_nhds ?_ ?_)
    · exact (continuous_diracProba.tendsto _).comp ((Real.continuous_sqrt.tendsto b).comp hab)
    · exact (ProbabilityMeasure.continuous_pi.tendsto _).comp
        (tendsto_pi_nhds.mpr fun p => step_tendsto h0 h1 hab h h' hσ p)
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim
    (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
  refine (this.congr fun k => ?_).trans_eq (congrArg 𝓝 ?_)
  · exact gridLaw_integral (h k).toStickyNoise hσ S hg _
  · exact gridLaw_integral h'.toStickyNoise hσ S hg _

end TetrominoDeposition.Mix.Frac
