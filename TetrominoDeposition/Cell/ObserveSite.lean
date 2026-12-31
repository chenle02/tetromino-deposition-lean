/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
As in the passage-time arguments of D. J. Aldous, Weak Concentration for First Passage
Percolation Times on Graphs and General Increasing Set-valued Processes (2016), and T. Sudijono,
A Linear Variance Bound for Ballistic Deposition (2026), we bound the jumps of a conditional
mean. As we reveal more clock rings, less time remains until the fixed end time.
-/
module

public import TetrominoDeposition.Cell.ErrorDerivative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma moment_comparison (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hf : LocalRead A F) (hu : |u| ≤ U)
    (hθ : |θ| ≤ 1/(2 * gainBound α U)) (ht : 0 ≤ t) :
    readMean P N B u (expRead θ F) t ≤
      Real.exp (θ * readMean P N B u F ((1+gainBound α U*θ)*t)) := by
  obtain ⟨hθ',hp⟩ := rescale_pos (gainBound_ge α ((abs_nonneg _).trans hu)) hθ
  let a := 1+gainBound α U*θ
  have hc : ReadComparison α u (readError P N B u θ a) (readLevel θ) := by
    refine ⟨fun _ => error_initial h _ _ _ _,fun hg => read_level_step h ha hg hu hθ',?_,
      fun hg => error_derivative h ha hg hu hθ' hp⟩
    intro T
    refine ⟨siteMoment P N B u |θ| T,integral_nonneg fun _ => (Real.exp_pos _).le,
      fun hg _ _ ht => error_upper h hg ht _ _ _⟩
  exact sub_nonpos.mp (hc.nonpos hf ht)

lemma site_readout (z : ℤ) : LocalRead {z} (fun h => h z) := by
  refine ⟨Finset.singleton_nonempty _,measurable_pi_apply _,?_,fun _ _ h => h z,
    fun _ _ => rfl⟩
  exact fun _ _ h => h (by simp)

lemma seed_comparison (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hu : |u| ≤ U) (hθ : |θ| ≤ 1/(2 * gainBound α U)) (z : ℤ) (t : Time) :
    let X := fun s => scoreFromZero N (marks ∘ B) .output u z s
    let a := 1+gainBound α U*θ
    (∫ ω, Real.exp (θ*X t ω) ∂P) ≤ Real.exp (θ * ∫ ω, X (a.toNNReal*t) ω ∂P) := by
  intro X a
  simpa only [readMean,expRead,scoreProfile,Real.toNNReal_coe,
    Real.toNNReal_mul' (show 0 ≤ (t:ℝ) from t.coe_nonneg)] using
    moment_comparison h ha (site_readout z) hu hθ t.coe_nonneg

end TetrominoDeposition.Cell
