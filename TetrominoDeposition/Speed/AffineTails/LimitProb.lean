/-
Le Chen. Unit (iii) AffineTails: if an event `E` (not necessarily measurable) lies
almost surely inside the eventually-dense intersection of a sequence of measurable
events `En` each of probability at most `B`, then the outer probability of `E` is
at most `B`. Uses monotone-union continuity `Monotone.measure_iUnion` for
`F N = ⋂ m, En (N + m)` and the fact `F N ⊆ En N`. No convergence of real
probabilities is needed; the bound is uniform in `n` before taking the limit.
-/
module

public import TetrominoDeposition.Speed.AffineTails.MeasIndep
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace TetrominoDeposition.Speed
namespace AffineTails

/-- Limit lemma for dyadic-rounded stop chains: a.e. `E ⊆ ⋃ N, ⋂ m, En (N + m)`
and uniform `P.real (En n) ≤ B` imply `P.real E ≤ B`. -/
lemma prob_le_of_ae_eventually {S : Type*} [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {E : Set S} {En : ℕ → Set S} {B : ℝ}
    (hEm : ∀ n : ℕ, MeasurableSet (En n)) (hEB : ∀ n : ℕ, P.real (En n) ≤ B)
    (hae : ∀ᵐ ω ∂P, ω ∈ E → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ω ∈ En n) :
    P.real E ≤ B := by
  have hB0 : (0 : ℝ) ≤ B := by
    have h0 : (0 : ℝ) ≤ P.real (En 0) := measureReal_nonneg
    linarith [hEB 0]
  set F : ℕ → Set S := fun N => ⋂ m : ℕ, En (N + m) with hF_def
  have hFm : ∀ N : ℕ, MeasurableSet (F N) := by
    intro N
    apply MeasurableSet.iInter
    intro m
    exact hEm (N + m)
  have hFmono : Monotone F := by
    intro N1 N2 hN ω hω
    apply Set.mem_iInter.mpr
    intro m
    have hmem : ω ∈ En (N1 + (N2 - N1 + m)) := Set.mem_iInter.mp hω (N2 - N1 + m)
    have heq : N1 + (N2 - N1 + m) = N2 + m := by omega
    rwa [heq] at hmem
  have hFsub : ∀ N : ℕ, F N ⊆ En N := by
    intro N ω hω
    exact Set.mem_iInter.mp hω 0
  have hFprobEN : ∀ N : ℕ, P (F N) ≤ ENNReal.ofReal B := by
    intro N
    have h1 : P.real (F N) ≤ B := le_trans (measureReal_mono (hFsub N)) (hEB N)
    rw [measureReal_def] at h1
    have h2 := ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_toReal (measure_ne_top P (F N))] at h2
  have haeU : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ ⋃ N : ℕ, F N := by
    filter_upwards [hae] with ω hω hE
    obtain ⟨N, hN⟩ := hω hE
    apply Set.mem_iUnion.mpr
    refine ⟨N, ?_⟩
    apply Set.mem_iInter.mpr
    intro m
    exact hN (N + m) (Nat.le_add_right N m)
  have hEN : P E ≤ ENNReal.ofReal B := by
    apply le_trans (measure_mono_ae haeU)
    rw [hFmono.measure_iUnion]
    exact iSup_le hFprobEN
  exact real_le_of_measure_ofReal P hB0 hEN

end AffineTails
end TetrominoDeposition.Speed
