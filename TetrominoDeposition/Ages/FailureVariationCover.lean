/-
Le Chen. Integrate a cost covered by one of countably many site costs. Book, Chapter 14.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ages.Diagram

/-- Truncate the finite sums at the cost itself. They then agree with
the cost as soon as they include any witness. -/
lemma failure_cover {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {g : ℤ → Ω → ℝ} {b : ℤ → ℝ}
    (hf : Integrable f P) (hn : ∀ ω, 0 ≤ f ω)
    (hg : ∀ x, Integrable (g x) P) (hp : ∀ x ω, 0 ≤ g x ω)
    (hc : ∀ᵐ ω ∂P, ∃ x, f ω ≤ g x ω)
    (hs : Summable b) (hb : ∀ x, (∫ ω, g x ω ∂P) ≤ b x) :
    (∫ ω, f ω ∂P) ≤ ∑' x, b x := by
  let S (I : Finset ℤ) (ω : Ω) := ∑ x ∈ I, g x ω
  let F (I : Finset ℤ) (ω : Ω) := min (f ω) (S I ω)
  have hi (I : Finset ℤ) : Integrable (S I) P :=
    integrable_finsetSum I (fun x _ => hg x)
  have hi' (I : Finset ℤ) : Integrable (F I) P := hf.inf (hi I)
  have hu (I : Finset ℤ) : ∀ᵐ ω ∂P, ‖F I ω‖ ≤ f ω := by
    filter_upwards with ω
    have h₀ : 0 ≤ F I ω :=
      le_min (hn ω) (Finset.sum_nonneg fun x _ => hp x ω)
    rw [Real.norm_of_nonneg h₀]
    exact min_le_left _ _
  have hl : ∀ᵐ ω ∂P, Tendsto (fun I => F I ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hc] with ω hω
    obtain ⟨x,hx⟩ := hω
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ({x} : Finset ℤ)] with I hI
    exact min_eq_left (hx.trans (Finset.single_le_sum (f := fun y => g y ω)
      (fun y _ => hp y ω) (Finset.singleton_subset_iff.mp hI)))
  have ht := tendsto_integral_filter_of_dominated_convergence f
    (Eventually.of_forall fun I => (hi' I).aestronglyMeasurable) (Eventually.of_forall hu) hf hl
  refine le_of_tendsto ht (Eventually.of_forall fun I => ?_)
  refine (integral_mono (hi' I) (hi I) (fun _ => min_le_right _ _)).trans ?_
  unfold S
  rw [integral_finsetSum _ (fun x _ => hg x)]
  exact (Finset.sum_le_sum (fun x _ => hb x)).trans
    (hs.sum_le_tsum I (fun x _ => (integral_nonneg (hp x)).trans (hb x)))

end TetrominoDeposition.Ages.Diagram
