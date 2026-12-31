/-
Le Chen. Counting only complete blocks for the late lower bound. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Projection
public import TetrominoDeposition.Ring.LateLower.Effect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

open Passages

/-- One common drop on each complete block. No event is imposed on
the remainder, which is part of the suffix for every comparison. -/
lemma blocks (hr : BlockReplace.{v}) (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    {T A η : ℝ} (hT : 0 < T) (hA : 0 < A) (hη : 0 < η) (c C : ℝ)
    (hR : ∀ t u : Time, t ≤ u →
      let R := fun ω => flatRange (window L N M t u ω)
      MemLp R 4 P ∧ lpNorm R 4 P ≤ C*A)
    (hD : ∀ t u : Time, t ≤ u → (u:ℝ)-t = T →
      let D := fun ω => cost (window L N M t u ω) c
      MemLp D 4 P ∧ lpNorm D 4 P ≤ C*A)
    (hE : ∀ t u : Time, t ≤ u → (u:ℝ)-t = T →
      η ≤ P.real (window L N M t u ⁻¹' lowWords L (c - (2*C+2)*A)))
    {t u : Time} (htu : t ≤ u) (hs : T ≤ (u:ℝ)-t) (z : Option (ZMod L)) :
    Real.sqrt (η/2) * A * Real.sqrt (((u:ℝ)-t)/T) ≤
      Real.sqrt (variance (output z N M t u) P) := by
  let m := ⌊((u:ℝ)-t)/T⌋₊
  let H := c - (2*C+2)*A
  let E := event L N M t T H
  have hm' (i : ℕ) : cut t T i ≤ cut t T (i+1) := cut_mono t T (Nat.le_succ i)
  have he (i : ℕ) : MeasurableSet (E i) :=
    (slice_meas L hm _ _) (to_countable (lowWords L H)).measurableSet
  have hp (i : ℕ) : η ≤ P.real (E i) := hE _ _ (hm' i) (cut_length t hT i)
  have hv : A^2 * ∑ i ∈ Finset.range m, P.real (E i) ≤
      variance (output z N M t u) P := by
    refine project (output_two hm hL htu z) hA (fun i _ => he i)
      (fun i _ j _ hij => pair_events L hm t T H hij) ?_
    intro i hi
    obtain ⟨hr₁,hr₂⟩ := hR _ _ (cut_start t T i)
    obtain ⟨hd₁,hd₂⟩ := hD _ _ (hm' i) (cut_length t hT i)
    exact effect hr hm hL z hA c C (cut_start t T i) (hm' i) (cut_end htu hT hi)
      hr₁ hr₂ hd₁ hd₂
  have hsum : (((u:ℝ)-t)/T)/2 * η ≤ ∑ i ∈ Finset.range m, P.real (E i) := by
    refine (mul_le_mul_of_nonneg_right (floor_half hT hs) hη.le).trans ?_
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,m] using
      Finset.sum_le_sum (s := Finset.range m) (fun i _ => hp i)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg (hT.le.trans hs) hT.le)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hsum (sq_nonneg A)).trans hv)
  ring

end TetrominoDeposition.Ring.Late
