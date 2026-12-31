/-
Le Chen. The Poisson variance rate from the late row at fixed width. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.MatchingRates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring.MatchingRates

open Graphical Crossover

/-- Divide the column bounds by physical time before taking the limit.
The mean already has this same limit. -/
lemma late {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Time → Ω → Surface L} {B : ℝ → ℝ} {T c C r : ℝ} (hT : 0 < T)
    (lim : limits P H (fun t => (t:ℝ)) r)
    (tab : ∀ t : Time, T ≤ (t:ℝ) → ScaleTable P (H t) B T t c C) :
    bounds c C r ((L:ℝ) / T) := by
  have ht : Tendsto (fun t : Time => (t:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h : ∀ᶠ t : Time in atTop,
      bounds c C (variance (fun ω => H t ω 0) P / (t:ℝ)) ((L:ℝ) / T) := by
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with t h
    have hp : 0 < (t:ℝ) := hT.trans_le h
    obtain ⟨lo, hi⟩ := ((tab t h).2.2.2.2 h).2.1
    have eq (a : ℝ) : a * ((L:ℝ) / T) * t = a * ((L:ℝ) * t / T) := by
      rw [mul_assoc, div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hp).mpr ((eq c).trans_le lo), (div_le_iff₀ hp).mpr (hi.trans_eq (eq C).symm)⟩
  exact ⟨ge_of_tendsto lim.1 (h.mono fun _ ht => ht.1),
    le_of_tendsto lim.1 (h.mono fun _ ht => ht.2)⟩

end TetrominoDeposition.Ring.MatchingRates
