/-
Le Chen. P:sh-chord B2. The first duration below the cutoff and its cost. Adapted from
Cell/Edge/Joining. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Joining.Schedule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Joining

open Graphical Cell

open Link.MarkReplace
open Filter
open Edge (lev lev_coe nnJ nnJ_ge nn_lev)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}
  {r T v M C δ ε η d a H l₀ : ℝ} {J i I : ℕ} {t : Time}

/-- Stop when the next single window is too short. The remaining normalized
duration is large enough for the terminal connection and small enough to
pay for its missing speed and its possible negative weight. -/
lemma stop {u A K : ℝ} (hu : 1 ≤ u) (hJ : u ≤ J) (hl : 1 ≤ l₀)
    (ht : 12*J*l₀ ≤ (t:ℝ)) (hK : 1 ≤ K) (v H : ℝ)
    (hA : 0 < A) (ha : ∀ m : ℕ, ((m:ℝ)+3)^2 ≤ A * ((2:ℝ)^(1/16:ℝ))^m) :
    ∃ I : ℕ, (∀ i < I, l₀ ≤ (lev t J i:ℝ) ∧ (lev t J i:ℝ) ≤ t) ∧
      u ≤ left t I ∧ left t I * (v+H) ≤
        (2*J*l₀*A*|v+H|) * (K*(t:ℝ)^(1/16:ℝ)) := by
  have hj := hu.trans hJ
  have hj0 := zero_lt_one.trans_le hj
  have hl0 := zero_lt_one.trans_le hl
  have ht' : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨i,hi,hstop⟩ := Edge.level_count (by positivity) ht
  obtain ⟨hlo,hhi⟩ := Edge.tau_bounds (hi i (Nat.lt_succ_self i)) hstop
  refine ⟨i+1,?_,?_,?_⟩
  · intro j hj'
    rw [lev_coe,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hs : (1:ℝ) ≤ 12*J*2^j := by nlinarith
    exact ⟨by linarith [hi j hj'],le_mul_of_one_le_right ht'.le hs⟩
  · refine hJ.trans (le_trans ?_ hlo)
    refine (le_mul_of_one_le_right hj0.le hl).trans (le_mul_of_one_le_right (by positivity) ?_)
    have : (0:ℝ) ≤ ((i+1:ℕ):ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hpow : (2:ℝ)^(i+1) ≤ t := by
      rw [pow_succ]
      have : (2:ℝ) ≤ 12*J*l₀ := by nlinarith
      refine le_trans ?_ (hi i (Nat.lt_succ_self i))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact Edge.cost_real hj0.le hl0.le hA hK (left_nonneg t _) hhi hpow (ha (i+1))

end TetrominoDeposition.Sh.ChordEdge.Joining
