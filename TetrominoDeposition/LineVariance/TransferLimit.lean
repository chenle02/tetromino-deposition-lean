/- Le Chen. T:line-variance. Book, Chapter 5. -/
module

public import TetrominoDeposition.LineVariance.TransferDepth
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped Topology

namespace TetrominoDeposition.LineVariance.Transfer

open Graphical TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {L : ℕ} [NeZero L] {t : Time}
  {N : Ω → Counts} {B : Ω → Marks}

private lemma truncate_error (x y R : ℝ) (hr : 0 < R) :
    |x-y| ≤ min |x-y| R + (2 * (x^2 + y^2)) / R := by
  rcases le_total |x-y| R with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  refine le_trans ?_ (le_add_of_nonneg_left hr.le)
  apply (le_div_iff₀ hr).mpr
  calc
    |x-y| * R ≤ |x-y| * |x-y| := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = (x-y)^2 := by rw [← sq, sq_abs]
    _ ≤ _ := by nlinarith [sq_nonneg (x+y)]

/-- On a common space, eventual equality gives convergence of expectations
under a uniform second moment. Truncate the absolute error itself. -/
lemma integral_limit {F : ℕ → Ω → ℝ} {G : Ω → ℝ} {C : ℝ}
    (hf : ∀ i, Integrable (F i) P) (hg : Integrable G P)
    (h2 : ∀ i, Integrable (fun ω => F i ω ^ 2) P ∧ (∫ ω, F i ω ^ 2 ∂P) ≤ C)
    (hg2 : Integrable (fun ω => G ω ^ 2) P)
    (he : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, F i ω = G ω) :
    Tendsto (fun i => ∫ ω, F i ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ep := half_pos hε
  let B := 2 * (C + ∫ ω, G ω ^ 2 ∂P)
  obtain ⟨R,hr⟩ := exists_gt (max 0 (B / (ε/2)))
  have hr0 := (le_max_left _ _).trans_lt hr
  have small : B / R < ε/2 := (div_lt_iff₀ hr0).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt hr))
  let U (i : ℕ) (ω : Ω) := min |F i ω - G ω| R
  have iu (i) : Integrable (U i) P :=
    ((hf i).sub hg).abs.inf (integrable_const R)
  have hu : Tendsto (fun i => ∫ ω, U i ω ∂P) atTop (𝓝 0) := by
    have lim : ∀ᵐ ω ∂P, Tendsto (fun i => U i ω) atTop (𝓝 0) := by
      filter_upwards [he] with ω hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with i hi
      simp [U,hi, min_eq_left hr0.le]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := P) (F := U) (f := fun _ => 0) (fun _ => R)
      (fun i => (iu i).aestronglyMeasurable) (integrable_const R)
      (fun i => Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (show 0 ≤ U i ω from le_min (abs_nonneg _) hr0.le)]
        exact min_le_right _ _) lim
  filter_upwards [hu.eventually (gt_mem_nhds ep)] with i hi
  have it : Integrable (fun ω => 2 * (F i ω ^ 2 + G ω ^ 2) / R) P := (((h2 i).1.add hg2).const_mul 2).div_const R
  rw [Real.dist_eq,← integral_sub (hf i) hg,← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((iu i).add it)
    (Eventually.of_forall fun ω => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact truncate_error _ _ R hr0
  simp only [Pi.add_apply]
  rw [integral_add (iu i) it]
  have et : (∫ ω, 2 * (F i ω ^ 2 + G ω ^ 2) / R ∂P) ≤ B / R := by
    rw [integral_div,integral_const_mul,integral_add (h2 i).1 hg2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left (h2 i).2 _) (by norm_num)) hr0.le
  exact (add_lt_add hi (et.trans_lt small)).trans_eq (add_halves ε)

/-- At each fixed time the same argument gives every natural moment. -/
lemma moments (hm : HeightMoments P N B t 0)
    (hl : ∀ (L : ℕ) [NeZero L], 9 ≤ L → CenteredLaw μ P N B L t)
    (he : ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop, coupledHeight (i+9) (N ω) (B ω) t =
      (lineHeight (N ω) (B ω) t 0 : ℝ)) (q : ℕ) :
    Tendsto (fun i : ℕ => ∫ ω, (coupledHeight (i+9) (N ω) (B ω) t) ^ q ∂P) atTop
      (𝓝 (∫ ω, (lineHeight (N ω) (B ω) t 0 : ℝ) ^ q ∂P)) := by
  have line (k : ℕ) : Integrable (fun ω => (lineHeight (N ω) (B ω) t 0 : ℝ) ^ k) P := by
    simpa only [Real.norm_eq_abs,Nat.abs_cast] using
      (hm.power k (by simp)).integrable_norm_pow'
  have rings (i k : ℕ) := ring_power (L := i+9) (by omega) (hl _ (by omega)) k
  refine integral_limit (C := momentBound t (q*2)) (fun i => (rings i q).1)
    (line q) (fun i => ?_) ?_ ?_
  · simpa only [pow_mul] using rings i (q*2)
  · simpa only [pow_mul] using line (q*2)
  · exact he.mono fun _ hw => hw.mono fun _ eq => congrArg (· ^ q) eq

end TetrominoDeposition.LineVariance.Transfer
