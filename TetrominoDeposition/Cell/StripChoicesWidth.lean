/-
Le Chen. Integer cutoffs and the admissible shifts. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripChoicesRatios
public import TetrominoDeposition.Cell.PartitionRangesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripChoices

lemma widths {H : ℕ} {K ζ a u T r t : ℝ} {v : ℝ → ℝ}
    (hv : ConvexOn ℝ univ v) (he : ∀ x, v (-x) = v x)
    (hH : 2040000 ≤ (H:ℝ)) (hk : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : RangeCutoff v a (periodRatio H) T)
    (hr : Relevant (powers H K ζ) v a u T r)
    (hl : t ∈ Icc (T/periodRatio H) (2*T)) :
    let R := periodRatio H
    let W := fun x => widthScale (powers H K ζ) v a u x r
    0 < W t ∧ 0 ≤ W T ∧ R^4*W T < R^10*(⌈W t⌉₊:ℝ) := by
  intro R W
  have hh : 204000 ≤ (H:ℝ) := by linarith
  have ho := range_order hH hk hz hz'
  have ht' := ((numericalScales H K ζ hh hk hz hz' v hv he a u T hr.1 ht.time ht.tiny
    r hr.2.2.1).1 t hl).1
  have hw : 0 < W t := scale_width_pos ho.valid hv he hr.1 ht' hr.2.2.1
  have hw' : 0 < W T := scale_width_pos ho.valid hv he hr.1 ht.time hr.2.2.1
  have hm : W T ≤ R*W t :=
    (range_ratios hv he ho.valid hr.1 hr.2.2.1 ht.time ho.period ht' hl).2
  have hR : 1 < R := lt_of_lt_of_le (by norm_num) (period_large hh)
  refine ⟨hw,hw'.le,?_⟩
  calc
    _ ≤ R^4*(R*W t) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = R^5*W t := by ring
    _ < R^10*W t := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hR (by decide)) hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

lemma shifts_ok (H W : ℕ) :
    let L := (2^H:ℕ)^300
    (base H)^300 ≤ 2*(L:ℝ)+1 ∧
    ∀ x ∈ shifts L, |((x*(W:ℤ):ℤ):ℝ)| ≤ (base H)^300*(W:ℝ) := by
  intro L
  have hL : (L:ℝ) = (base H)^300 := by
    simp only [L,base,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hL]
  refine ⟨by linarith [Nat.cast_nonneg (α:=ℝ) L],?_⟩
  intro x hx
  have h : |x| ≤ (L:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hx)
  rw [Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) W)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg W)

end StripChoices

end TetrominoDeposition.Cell
