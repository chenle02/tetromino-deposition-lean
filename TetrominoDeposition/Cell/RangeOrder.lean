/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PeriodSaving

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

structure RangeOrder (H : TailParameters) (q R A : ℝ) : Prop where
  valid : H.Valid
  tau : H.τ+H.ε ≤ 1
  piece : 1/8 ≤ piecePower H
  moment : 16 ≤ q
  enough : 1 ≤ H.ε*q
  big : 1 ≤ A
  grow : 1000*(4096*A) ≤ R
  edge : (R^5)^H.τ ≤ 2
  width : (R^6)^H.ε ≤ 2
  saving : (40000000/A)^q ≤ R^(-(12032:ℝ))

lemma RangeOrder.ratio (ho : RangeOrder H q R A) : 10000 ≤ R := by
  linarith only [ho.big,ho.grow]

lemma RangeOrder.period (ho : RangeOrder H q R A) : 1 ≤ R := by
  linarith only [ho.ratio]

lemma RangeOrder.base_le (ho : RangeOrder H q R A) : A ≤ R := by
  linarith only [ho.big,ho.grow]

lemma range_order {K ζ : ℝ} (hX : 2040000 ≤ X) (hK : 1 ≤ K)
    (hz : 0 < ζ) (hz' : ζ ≤ 1) :
    RangeOrder (powers X K ζ) (momentOrder X) (periodRatio X) (base X) := by
  let H := powers X K ζ
  have h₀ : 204000 ≤ X := by linarith
  have hv : H.Valid := powers_valid h₀ hK hz hz'
  have h₁ : H.δ+H.ε ≤ H.τ := exponent_room h₀
  have h₂ : H.τ ≤ 1/1000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [high_power h₀ (j:=3) (by decide)])
  have hx := zero_lt_one.trans_le (show 1 ≤ periodRatio X by linarith [period_large h₀])
  obtain ⟨_,ha,hg⟩ := base_multiple hX
  refine ⟨hv,?_,?_,?_,(moment_large h₀).2.le,by linarith only [ha],hg,?_,?_,period_saving hX⟩
  · change H.τ+H.ε ≤ 1
    linarith [hv.hδ]
  · change 1/8 ≤ piecePower H
    unfold piecePower
    linarith [hv.hε]
  · unfold momentOrder
    linarith [high_power h₀ (j:=10) (by decide)]
  · rw [← Real.rpow_natCast_mul hx.le]
    exact period_small_power h₀ (by norm_num) (by norm_num; linarith)
  rw [← Real.rpow_natCast_mul hx.le]
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith [period_large h₀]) ?_).trans
    (period_small_power (K:=K) (ζ:=ζ) h₀ (by norm_num : (0:ℝ) ≤ 6) (by linarith))
  change ((6:ℕ):ℝ)*H.ε ≤ 6*H.τ
  push_cast
  linarith [hv.hδ]

end Chord

end TetrominoDeposition.Cell
