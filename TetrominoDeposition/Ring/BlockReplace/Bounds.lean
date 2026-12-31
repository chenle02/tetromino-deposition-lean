/-
Le Chen. Integrability of the comparison from the two outside lengths. Book L:rc-late, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Observable
public import TetrominoDeposition.Ring.BlockReplace.Readout

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring.BlockReplace

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma proxy_abs (z : Option (ZMod L)) (c : ℝ) {a u : List (Letter L)}
    (ha : Fits a) (hu : Fits u) :
    |proxy z c a u| ≤ 4*(a.length:ℝ) + |c| + 4*(u.length:ℝ) := by
  obtain ⟨x,hx⟩ := peak_attained (run a 0)
  apply readout_abs
  intro i
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ?_ le_rfl)) ?_)
  · rw [abs_of_nonneg (show 0 ≤ run a 0 x from run_grows ha 0 x)]
    exact run_bound ha x
  · rw [abs_of_nonneg (show 0 ≤ run u 0 i from run_grows hu 0 i)]
    exact run_bound hu i

/-- No moment of the middle word is required for the comparison. -/
lemma proxy_integrable [IsProbabilityMeasure P] (z : Option (ZMod L)) (c : ℝ)
    {a u : Ω → List (Letter L)} (ma : Measurable a) (mu : Measurable u)
    (ha : ∀ᵐ ω ∂P, Fits (a ω)) (hu : ∀ᵐ ω ∂P, Fits (u ω))
    (ia : Integrable (fun ω => ((a ω).length : ℝ)) P)
    (iu : Integrable (fun ω => ((u ω).length : ℝ)) P) :
    Integrable (fun ω => proxy z c (a ω) (u ω)) P := by
  have hm := (proxy_meas z c).comp (ma.prodMk mu)
  refine (((ia.const_mul 4).add (integrable_const |c|)).add (iu.const_mul 4)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ha,hu] with ω hω hω'
  rw [Real.norm_eq_abs]
  exact proxy_abs z c hω hω'

end TetrominoDeposition.Ring.BlockReplace
