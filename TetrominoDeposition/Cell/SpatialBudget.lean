/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma interval_budget (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q s D h)
    (ha : RangeLaw P N M H (velocity P N (marks ∘ M)) a T q)
    (hw : rangeSlope (velocity P N (marks ∘ M)) a b s h R w)
    (hν : |ν| ≤ 1) (d t : Time) :
    let v := velocity P N (marks ∘ M)
    P.real (intervalFailure N M v d ν (R^8*D) w (A*h) t s) ≤ 8*stripBudget R r q := by
  intro v
  have ho := hf.ord
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hs := zero_lt_one.trans_le hf.duration
  have he := mul_pos (zero_lt_one.trans_le ho.big) hh
  have hJ : 2 ≤ R^8*D := by
    have h₁ := pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 8)
    rw [pow_one] at h₁
    exact (by linarith only [h₁,ho.ratio] : 2 ≤ R^8).trans
      (le_mul_of_one_le_right (by positivity) hf.bigD)
  have hle (l : Time) (hl : 1 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ s) :
      v w ≤ pieceTolerance s (A*h) l ∧ ∀ t : Time,
      P.real (spatialFailure N M v d ν (R^8*D) w (pieceTolerance s (A*h) l) t l) ≤
        4*stripBudget R r q*((l:ℝ)/s)^2 := by
    refine ⟨tolerance_above hc hf hw.1 hl hu,?_⟩
    intro u
    have h₁ := range_strips hc hf ha hw hl hu
    have hp := budget_pos (zero_lt_one.trans_le ho.period) (zero_lt_one.trans_le hf.level) q
    rw [mul_assoc 4]
    exact spatial_union h₁ (by linarith) (tolerance_pos he (zero_lt_one.trans_le hl) hs)
      (by positivity) ν d u
  have hm := dyadic_total hc hν hJ hs he d hle s hf.duration le_rfl t
  rw [pieceTolerance,div_self hs.ne',Real.one_rpow,mul_one,one_pow,mul_one] at hm
  exact hm.trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
