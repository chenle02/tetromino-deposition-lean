/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SmallSiteTail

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma short_strip (hc : MarkedClocks α P N M) (ht : 1 ≤ T)
    (hq : 8 ≤ q) (hl : 1 ≤ (l:ℝ)) (hs : (l:ℝ) ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hC : C ≤ tp T 1) (hC' : 0 < C) (he : e = pieceTolerance L (A*h) l)
    (hw : |w| < a) (hf : SiteTail P N M a C q)
    (hcase : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e)
    (hr : 1 ≤ r) (hr' : r ≤ T) (hR : 0 < R) (hR' : R^((12020:ℝ)) ≤ T)
    (hJ : 0 ≤ J) (hJ' : J+2 ≤ T^2) (t : Time) (X : ℝ) :
    P.real (stripHigh N M (velocity P N (marks ∘ M)) t l w J (p*e) X)*p^2 ≤
      stripBudget R r q*((l:ℝ)/L)^2 := by
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hp
  have h₃ := zero_lt_one.trans_le hA
  have h₄ := (tp_pos ht _).trans_le hh
  have ht' : 0 < e := he.symm ▸ tolerance_pos (mul_pos h₃ h₄) h₁ (h₁.trans_le hs)
  have h₅ : L ≤ T^2 := by
    rw [← Real.rpow_two]
    exact hL.trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1002:ℝ)/1000 ≤ 2))
  exact (single_strip hJ (by positivity : 0 ≤ T^(-15*q)) (mul_pos h₂ ht') X
    (small_site_tail hc ht hq hl hs hL hh hA hp hC hC' he hw hf hcase t)).trans
    ((mul_le_mul_of_nonneg_right hJ' (by positivity)).trans
      (very_small_budget ht hr hr' hq hR hR' hl hs h₅))

end Chord

end TetrominoDeposition.Cell
