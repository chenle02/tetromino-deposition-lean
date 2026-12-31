/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.IntervalMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ℝ} {Y : ℤ → Ω → ℝ} {C : ℝ}

open scoped Topology

/-- A single random choice of an integer is enough. It need not be
selected measurably. Only the summands and their finite sums are read. -/
lemma integral_cover (hx : Integrable X P) (hn : ∀ ω, 0 ≤ X ω)
    (hy : ∀ i, Integrable (Y i) P) (hp : ∀ i ω, 0 ≤ Y i ω)
    (he : ∀ᵐ ω ∂P, ∃ i, X ω ≤ Y i ω)
    (hb : ∀ s : Finset ℤ, ∑ i ∈ s, (∫ ω, Y i ω ∂P) ≤ C) :
    (∫ ω, X ω ∂P) ≤ C := by
  let s (k : ℕ) := Finset.Icc (-(k:ℤ)) (k:ℤ)
  let F (k : ℕ) ω := ∑ i ∈ s k, Y i ω
  let G (k : ℕ) ω := min (X ω) (F k ω)
  have hi (k : ℕ) : Integrable (F k) P := integrable_finsetSum _ (fun i _ => hy i)
  have hg (k : ℕ) : Integrable (G k) P := hx.inf (hi k)
  have h₁ (k : ℕ) : ∀ᵐ ω ∂P, ‖G k ω‖ ≤ X ω := by
    filter_upwards with ω
    have hl : 0 ≤ G k ω := le_min (hn ω) (Finset.sum_nonneg fun i _ => hp i ω)
    rw [Real.norm_of_nonneg hl]
    exact min_le_left _ _
  have h₂ : ∀ᵐ ω ∂P, Tendsto (fun k => G k ω) atTop (𝓝 (X ω)) := by
    filter_upwards [he] with ω hw
    obtain ⟨i,hi⟩ := hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with k hk
    have hm : i ∈ s k := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (min_eq_left (hi.trans (Finset.single_le_sum (f:=fun j => Y j ω)
      (fun j _ => hp j ω) hm))).symm
  apply le_of_tendsto (tendsto_integral_of_dominated_convergence X
    (fun k => (hg k).aestronglyMeasurable) hx h₁ h₂)
  filter_upwards with k
  refine (integral_mono (hg k) (hi k) (fun _ => min_le_right _ _)).trans ?_
  unfold F
  rw [integral_finsetSum _ (fun i _ => hy i)]
  exact hb _

end TetrominoDeposition.Cell
