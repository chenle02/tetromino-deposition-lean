/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {v h K z c C : ℝ}

def Uniform (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (v : ℝ) (B : ℝ → ℝ) (t₀ C c : ℝ) :=
  IntervalPenalty P N M v B t₀ C c ∧
    ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ s : Time, s ≤ t → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      flatRisk P N M v s y (z*B t) (z*(B t)^2) ≤ C * Real.exp (-(c*z))

omit [IsProbabilityMeasure P] in
lemma local_tails {B : ℝ → ℝ} {t₀ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hu : Uniform P N M v B t₀ C c)
    (D : LocalData Ω) (hn : D.N = N) (hm : D.A = M) (hv : D.v = v)
    (hb : ∀ n : ℕ, D.B n = B n) : FlatTails P D := by
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop t₀]
    with n htn s hsn y z hz
  have ht : t₀ ≤ ((2 * (n : Time) : Time):ℝ) := by
    push_cast
    linarith only [htn,Nat.cast_nonneg (α:=ℝ) n]
  have h := hu.2 _ ht s hsn y z hz
  simp only [flatRisk] at h
  rw [LocalData.width,hn,hm,hv,hb,neg_mul]
  push_cast at h ⊢
  exact h

omit [IsProbabilityMeasure P] in
lemma increase {η ε : ℝ} (he : ε ≤ η) (ht : directionTests P N M v t ε h K) :
    directionTests P N M v t η h K :=
  ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.trans he⟩

lemma weaken {a A z : ℝ} (hC : 0 < C) (hA : C ≤ A) (ha : a ≤ c) (hz : 1 ≤ z) :
    C * Real.exp (-(c*z)) ≤ A * Real.exp (-(a*z)) :=
  mul_le_mul hA (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hz))))
    (Real.exp_pos _).le (hC.le.trans hA)

end FixedTails

end TetrominoDeposition.Cell
