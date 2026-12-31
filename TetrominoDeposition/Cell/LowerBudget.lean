/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LowerEnvelope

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

lemma lower_budget (hf : RangeFrame H v a b T R A r q L D h) (hp : 1 ≤ p) :
    (envelope H v a b (p*L) (p*(A*h))/(p*(A*h)))^q ≤ stripBudget R r q := by
  have ho := hf.ord
  have hr := zero_lt_one.trans_le hf.level
  have hA := zero_lt_one.trans_le ho.big
  have hL := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hp' := zero_lt_one.trans_le hp
  have hu := envelope_nonneg ho.valid hf.slope (mul_pos hp' hL) v (p*(A*h))
  refine (Real.rpow_le_rpow (div_nonneg hu (by positivity)) (whole_envelope hf hp)
    (by linarith only [ho.moment] : 0 ≤ q)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
  exact mul_le_mul_of_nonneg_right
    (ho.saving.trans (Real.rpow_le_rpow_of_exponent_le ho.period (by norm_num))) (by positivity)

lemma lower_failure (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q s D h)
    (hk : H.K ∈ usable P N M H a q) (hj : 0 < j) :
    let v := velocity P N (marks ∘ M)
    P.real {ω | ¬lowerGrid (N ω) (marks (M ω)) v b h (4096*A) s j} ≤ stripBudget R r q := by
  intro v
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have ht : ((gridTime s j):ℝ) = (j:ℝ)*s := by simp [gridTime]
  have ht' : 1 ≤ ((gridTime s j):ℝ) := ht.symm ▸ one_le_mul_of_one_le_of_one_le hp hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le hf.ord.big
  have he : 0 < (j:ℝ)*(A*h) := by positivity
  have hu : P.real {ω | (j:ℝ)*(A*h) < |scoreError P N M (gridTime s j) b 0 ω|} ≤
      (envelope H v a b (gridTime s j) (j*(A*h))/(j*(A*h)))^q :=
    hk.2 _ ht' b hf.slope 0 _ he
  rw [ht] at hu
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hu.trans (lower_budget hf hp))
  intro ω hω
  have h₁ := lt_of_not_ge (show ¬lowerGrid (N ω) (marks (M ω)) v b h (4096*A) s j from hω)
  change (j:ℝ)*(A*h) < |lineScore (N ω) (marks (M ω)) 0 (initialWindow (gridTime s j))
    .output b-((gridTime s j):ℝ)*v b|
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith only [h₁,he]

end Chord

end TetrominoDeposition.Cell
