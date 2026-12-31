/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.SelectedTests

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
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma piece_bad_probability (hc : MarkedClocks α P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H)
    (hq : 8 ≤ q) (hk : H.K ∈ usable P N M H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (hl : 1000 ≤ (l:ℝ)) (hs : l ≤ s)
    (X : ℝ) (y : ℤ)
    (hm : tiltLoss (velocity P N (marks ∘ M)) a l X w +
      56*pieceTolerance s e l ≤ E+56*e) :
    let v := velocity P N (marks ∘ M)
    let h := pieceTolerance s e l
    let D := pieceBound H v a w s e E
    P.real (failedPiece N M v l a X h w y) ≤ 4*(D*((l:ℝ)/s)^(piecePower H))^q := by
  intro v h D
  have ha := (abs_nonneg w).trans_lt hw
  have hd : 0 < (l:ℝ) := by linarith
  have ht : (l:ℝ) ≤ s := hs
  have hu := hd.trans_le ht
  have hh : 0 < h := tolerance_pos he hd hu
  have hf := cell_convex hc
  have hc' := (trackingExpense H hH hr hp v hf (cell_even hc) a w s e E hw hu he hE).1
    l X hd ht hm
  have h₀ : 0 ≤ D := by
    have h₁ := envelope_nonneg hH hw hu v e
    unfold D pieceBound
    positivity
  have bound (p : ℝ) (h' : p ∈ pieceTilts v a l X h w) :
      P.real (excessSet N M v l y h p) ≤ (D*((l:ℝ)/s)^(piecePower H))^q := by
    obtain ⟨hi,_,_,hb⟩ := hc' p (test_location hf ha hd hh h')
    have hi' := envelope_nonneg hH hi (mul_pos share_pos hd) v (share*h)
    exact (excess_bound hc hk hl hi hh y).trans
      (Real.rpow_le_rpow (div_nonneg hi' (mul_pos share_pos hh).le) hb (by linarith))
  unfold failedPiece
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum bound).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast test_count v a l X h w) (by positivity)

end Chord

end TetrominoDeposition.Cell
