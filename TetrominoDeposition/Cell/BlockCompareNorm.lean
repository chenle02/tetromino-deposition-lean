/-
Le Chen. The second norm of a product from a first and two eighth moments. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.BlockCompareProof

/-- The weights 2/7, 3/14, 1/4, 1/4 split u²v². -/
lemma split_product {a K u v : ℝ} (ha : 0 < a) (hK : 1 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 2 * v ^ 2 ≤ a ^ ((2:ℝ)/7) * K *
      (2/7 * (u / a) + 3/14 * (u ^ 8 / K) + 1/4 * (v ^ 8 / K) + 1/4) := by
  have K0 : 0 < K := by linarith
  have h := Real.geom_mean_le_arith_mean4_weighted (w₁ := 2/7) (w₂ := 3/14) (w₃ := 1/4)
    (w₄ := 1/4) (p₁ := u / a) (p₂ := u ^ 8 / K) (p₃ := v ^ 8 / K) (p₄ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
    (by positivity) (by norm_num) (by norm_num)
  have eu : u ^ ((2:ℝ)/7) * (u ^ 8) ^ ((3:ℝ)/14) = u ^ 2 := by
    rw [← Real.rpow_natCast u 8, ← Real.rpow_mul hu, ← Real.rpow_add_of_nonneg hu
      (by norm_num) (by norm_num), ← Real.rpow_natCast u 2]
    norm_num
  have ev : (v ^ 8) ^ ((1:ℝ)/4) = v ^ 2 := by
    rw [← Real.rpow_natCast v 8, ← Real.rpow_mul hv, ← Real.rpow_natCast v 2]
    norm_num
  have eK : K ^ ((3:ℝ)/14) * K ^ ((1:ℝ)/4) ≤ K := by
    rw [← Real.rpow_add K0]
    exact (Real.rpow_le_rpow_of_exponent_le hK (by norm_num)).trans_eq (Real.rpow_one K)
  have hA : 0 < a ^ ((2:ℝ)/7) := Real.rpow_pos_of_pos ha _
  have h3 : 0 < K ^ ((3:ℝ)/14) := Real.rpow_pos_of_pos K0 _
  have h4 : 0 < K ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos K0 _
  rw [Real.div_rpow hu ha.le, Real.div_rpow (by positivity) K0.le,
    Real.div_rpow (by positivity) K0.le, ev, Real.one_rpow, mul_one] at h
  set R := 2/7 * (u / a) + 3/14 * (u ^ 8 / K) + 1/4 * (v ^ 8 / K) + 1/4 * 1 with hR
  have R0 : 0 ≤ R := by positivity
  have he : u ^ 2 * v ^ 2 = a ^ ((2:ℝ)/7) * (K ^ ((3:ℝ)/14) * K ^ ((1:ℝ)/4)) *
      (u ^ ((2:ℝ)/7) / a ^ ((2:ℝ)/7) * ((u ^ 8) ^ ((3:ℝ)/14) / K ^ ((3:ℝ)/14)) *
        (v ^ 2 / K ^ ((1:ℝ)/4))) := by
    rw [← eu]; field_simp
  rw [he]
  calc _ ≤ a ^ ((2:ℝ)/7) * (K ^ ((3:ℝ)/14) * K ^ ((1:ℝ)/4)) * R := by gcongr
    _ ≤ a ^ ((2:ℝ)/7) * K * R := by gcongr
    _ = _ := by rw [hR, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma product_bound {U V : Ω → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K)
    (mU : AEStronglyMeasurable U P) (mV : AEStronglyMeasurable V P)
    (iU : Integrable U P) (hU : (∫ ω, |U ω| ∂P) ≤ a)
    (iU8 : Integrable (fun ω => |U ω| ^ 8) P) (hU8 : (∫ ω, |U ω| ^ 8 ∂P) ≤ K)
    (iV8 : Integrable (fun ω => |V ω| ^ 8) P) (hV8 : (∫ ω, |V ω| ^ 8 ∂P) ≤ K) :
    MemLp (fun ω => U ω * V ω) 2 P ∧
      (∫ ω, (U ω * V ω) ^ 2 ∂P) ≤ a ^ ((2:ℝ)/7) * K := by
  have K0 : 0 < K := by linarith
  have i1 := (iU.abs.div_const a).const_mul (2/7)
  have i2 := (iU8.div_const K).const_mul (3/14)
  have i3 := (iV8.div_const K).const_mul (1/4)
  have i12 := i1.add i2
  have i123 := i12.add i3
  have i4 := i123.add (integrable_const (μ := P) ((1:ℝ)/4))
  have iR := i4.const_mul (a ^ ((2:ℝ)/7) * K)
  have hle : ∀ ω, (U ω * V ω) ^ 2 ≤ a ^ ((2:ℝ)/7) * K * (2/7 * (|U ω| / a) +
      3/14 * (|U ω| ^ 8 / K) + 1/4 * (|V ω| ^ 8 / K) + 1/4) := fun ω => by
    have := split_product ha hK (abs_nonneg (U ω)) (abs_nonneg (V ω))
    rwa [sq_abs, sq_abs, ← mul_pow] at this
  have i5 : Integrable (fun ω => (U ω * V ω) ^ 2) P :=
    iR.mono' ((mU.mul mV).pow 2) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  refine ⟨(memLp_two_iff_integrable_sq (mU.mul mV)).mpr i5, ?_⟩
  refine (integral_mono i5 iR hle).trans ?_
  have e : (∫ ω, (2/7 * (|U ω| / a) + 3/14 * (|U ω| ^ 8 / K) + 1/4 * (|V ω| ^ 8 / K) +
      (1:ℝ)/4) ∂P) = 2/7 * ((∫ ω, |U ω| ∂P) / a) + 3/14 * ((∫ ω, |U ω| ^ 8 ∂P) / K) +
      1/4 * ((∫ ω, |V ω| ^ 8 ∂P) / K) + 1/4 := by
    refine (integral_add i123 (integrable_const _)).trans ?_
    rw [integral_add' i12 i3, integral_add' i1 i2]
    simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
  have b1 := (div_le_one ha).mpr hU
  have b2 := (div_le_one K0).mpr hU8
  have b3 := (div_le_one K0).mpr hV8
  rw [integral_const_mul]
  change _ * (∫ ω, (2/7 * (|U ω| / a) + 3/14 * (|U ω| ^ 8 / K) + 1/4 * (|V ω| ^ 8 / K) +
      (1:ℝ)/4) ∂P) ≤ _
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

omit [IsProbabilityMeasure P] in
/-- Sums and differences of two variables with eighth moments at most K. -/
lemma eighth_add {X Y : Ω → ℝ} {K : ℝ} (mX : AEStronglyMeasurable X P)
    (mY : AEStronglyMeasurable Y P)
    (iX : Integrable (fun ω => |X ω| ^ 8) P) (hX : (∫ ω, |X ω| ^ 8 ∂P) ≤ K)
    (iY : Integrable (fun ω => |Y ω| ^ 8) P) (hY : (∫ ω, |Y ω| ^ 8 ∂P) ≤ K) :
    Integrable (fun ω => |X ω + Y ω| ^ 8) P ∧ (∫ ω, |X ω + Y ω| ^ 8 ∂P) ≤ 256 * K := by
  have iR := (iX.add iY).const_mul 128
  have hle : ∀ ω, |X ω + Y ω| ^ 8 ≤ 128 * (|X ω| ^ 8 + |Y ω| ^ 8) := fun ω =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 8).trans
      ((add_pow_le (abs_nonneg _) (abs_nonneg _) 8).trans_eq (by norm_num))
  have i : Integrable (fun ω => |X ω + Y ω| ^ 8) P :=
    iR.mono' (((mX.add mY).norm).pow 8) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨i, (integral_mono i iR hle).trans ?_⟩
  rw [integral_const_mul]
  change 128 * (∫ ω, (|X ω| ^ 8 + |Y ω| ^ 8) ∂P) ≤ _
  rw [integral_add iX iY]
  linarith

end TetrominoDeposition.Cell.BlockCompareProof
