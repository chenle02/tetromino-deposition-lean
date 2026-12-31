/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.TwoOutputTest
public import TetrominoDeposition.Cell.EnvelopeDuration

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
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma double_envelope (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (hf : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ (s:ℝ)) (he : 0 < e) :
    envelope H v a w (s+s:Time) e ≤ 2 * envelope H v a w s e := by
  have ht : 1 ≤ ((s+s:Time):ℝ) := by rw [NNReal.coe_add]; linarith
  have h := envelope_drop hH hv hf hw ht he
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by linarith : (1:ℝ)/2*e ≤ e)
  rw [show (1:ℝ)/2*((s+s:Time):ℝ) = (s:ℝ) by rw [NNReal.coe_add]; ring] at h
  have hk : (1:ℝ)/2 ≤ (1/2:ℝ)^((1:ℝ)/2+H.δ+H.ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) hH.room
  have h₀ := envelope_nonneg hH hw (zero_lt_one.trans_le ht) v e
  linarith only [(mul_le_mul_of_nonneg_right hk h₀).trans h]

lemma terminal_high_bound (hc : MarkedClocks α P N M) (hk : H.K ∈ usable P N M H a q)
    (t : Time) (hs : 1 ≤ (s:ℝ)) (hw : |w| < a) (he : 0 < e) (y : ℤ) :
    let v := velocity P N (marks ∘ M)
    P.real (terminalHigh N M v t s w e y) ≤ (envelope H v a w s e/e)^q := by
  intro v
  have hm : MeasurableSet {z : ℝ | e < |z - (s:ℝ)*v w|} :=
    measurableSet_lt measurable_const (show Measurable (fun z : ℝ => |z - (s:ℝ)*v w|) by fun_prop)
  have h := congrArg ENNReal.toReal ((later_distribution hc t s y w).measure_mem_eq hm)
  have hb : P.real {ω | e < |scoreError P N M s w y ω|} ≤ (envelope H v a w s e/e)^q :=
    hk.2 s hs w hw y e he
  refine le_trans (measureReal_mono ?_) (h.trans_le hb)
  intro ω hω
  have hh : (s:ℝ)*v w+e < lineScore (N ω) (marks (M ω)) y (spanWindow t s) .output w := hω
  change e < |laterValue (N ω) (marks (M ω)) t s y w - (s:ℝ)*v w|
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  simp only [laterValue,laterScores,move_initial,scores]
  linarith only [hh]

end Chord

end TetrominoDeposition.Cell
