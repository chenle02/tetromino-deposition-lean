/-
Le Chen. Proof of L:exit-band, third part: exponential moments of the
heights from the zero profile, the same for all sites. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.PathSum
public import TetrominoDeposition.Mix.NoiseExists
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile good)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r : ℝ}

/-- The heights from the zero profile. -/
def flat (r : ℝ) (N : Ω → Counts) (W : Ω → Noise) (x : ℤ) (s : Time) (ω : Ω) : ℝ :=
  noiseFlow r (N ω, W ω, fun _ => 0) x s

/-- The bound does not depend on the site and grows with the time. -/
def momentBound (z T : ℝ) : ℝ :=
  2 * Real.exp (T * (3 * Real.exp (2 * z) - 1 + z ^ 2 * Real.exp z / 2))

omit [IsProbabilityMeasure P] in
lemma flat_meas (h : StickyNoise P N W) (r : ℝ) (x : ℤ) (s : Time) :
    Measurable (flat r N W x s) :=
  (noiseFlow_measurable r x s).comp (h.clocks.1.prodMk (h.measurable.prodMk measurable_const))

/-- The height is the largest reward of a path down to the time zero. -/
lemma flat_reward {n : Counts} (hn : good n) {w : Noise} (hw : ∀ i, IsCadlag (w i)) (r : ℝ)
    (x : ℤ) (s : Time) :
    ∃ p ∈ noiseRoutes r n w 0 s x, noiseFlow r (n, w, fun _ => 0) x s = p.2.2 := by
  obtain ⟨y, hy⟩ := value_exists hn r w (fun _ => 0) true 0 s x
  obtain ⟨p, hp, he⟩ := hy.greatest.2.1
  exact ⟨p, hp, (hy.flow_eq hn.1 hw).trans (by simpa using he.symm)⟩

theorem flat_moment (h : CentredNoise v P N W) (hr : 0 ≤ r) (hr' : r ≤ 1) {z : ℝ} (hz : 0 < z)
    (x : ℤ) (s : Time) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (z * |flat r N W x s ω|)) ∂P) ≤
      ENNReal.ofReal (momentBound z s) := by
  have hp := (pathSum Ω P v r N W h hr hr' 0 s (zero_le (a := s)) x).2.2 0 0 z le_rfl
    (by simp) hz
  refine le_trans (lintegral_mono_ae ?_) (hp.2.trans_eq ?_)
  · filter_upwards [(Graphical.depth_and_good h.clocks).2, h.cadlag] with ω hn hw
    obtain ⟨p, hp, he⟩ := flat_reward hn hw r x s
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_tsum (fun p : noiseRoutes r (N ω) (W ω) 0 s x => ENNReal.ofReal (pathWeight x 0 z p))
        ⟨p, hp⟩)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hz.le)
    rw [flat, he]
    simp
  · simp [momentBound]

end TetrominoDeposition.Mix
