/-
Le Chen. The size functions a and D of E:power-affine-size and the choice of times.
Book, Chapter 14. Mathlib only.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

open Filter Set Topology

namespace TetrominoDeposition.Speed

/-- a(s) = 1 + sup_{0 ≤ j ≤ s} m(j) (E:power-affine-size). -/
def recordSize (m : ℝ → ℝ) (s : ℝ) : ℝ := 1 + sSup (m '' Icc 0 s)

/-- D(T) = sup_{s ≥ T} (T/s)^{3/4} a(s) (E:power-affine-size). -/
def horizonScale (m : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun s => (T / s) ^ ((3 : ℝ) / 4) * recordSize m s) '' Ici T)

/-- For a nonnegative continuous m that is unbounded and o(s^{3/4}):
D ≥ 1, D is nondecreasing, D(kT) ≤ k^{3/4} D(T), D → ∞, and D(t) = 1 + m(t)
at arbitrarily large t. -/
def AffineTimes : Prop :=
  ∀ m : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ m s) → ContinuousOn m (Ici 0) →
    ¬ BddAbove (m '' Ici 0) →
    Tendsto (fun s => m s / s ^ ((3 : ℝ) / 4)) atTop (𝓝 0) →
    (∀ T, 1 ≤ T → 1 ≤ horizonScale m T) ∧
    MonotoneOn (horizonScale m) (Ici 1) ∧
    (∀ T, 1 ≤ T → ∀ k : ℝ, 1 ≤ k →
      horizonScale m (k * T) ≤ k ^ ((3 : ℝ) / 4) * horizonScale m T) ∧
    Tendsto (horizonScale m) atTop atTop ∧
    ∀ T₀ : ℝ, ∃ t, T₀ ≤ t ∧ 1 ≤ t ∧ horizonScale m t = 1 + m t

end TetrominoDeposition.Speed
