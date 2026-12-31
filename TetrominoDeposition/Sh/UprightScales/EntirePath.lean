/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. Uniform entire-path tail for all maximizing
words. Book, Chapter 20. Adapted from Sh/Scales/EntirePath.lean for the upright bar (move
reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PathEdge

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {B h : Time → ℝ} {T U : Time} {K k ζ C c : ℝ}

lemma allowance (hc : 0 < c) (hk : 0 < k) (C : ℝ) :
    ∃ m A : ℝ, 1 ≤ m ∧ C * Real.exp (-(c * m)) ≤ 1 / 8 ∧ 1 ≤ A ∧
      4 * m ≤ k * A ^ (1/8 : ℝ) := by
  let m := max 1 (8 * C / c)
  have he : 8 * C ≤ c * m := (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨A,hA,hA'⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually
      (eventually_ge_atTop (4 * m / k)))).exists
  refine ⟨m,A,le_max_left _ _,?_,hA,(div_le_iff₀' hk).mp hA'⟩
  rw [Real.exp_neg,← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [he,Real.add_one_le_exp (c*m)]

lemma scale (hr : Upright.Scale.Ratios B h K k ζ) (hK : 0 < K) (hζ : 0 < ζ)
    (hT : 1 ≤ T) (hB : 0 < B T) (htu : T ≤ U) {A : ℝ} (hu : (U : ℝ) ≤ A * T) :
    B U ≤ K * A * B T := by
  have hp : (0 : ℝ) < T := by exact_mod_cast (zero_lt_one.trans_le hT)
  have h1 := (one_le_div hp).mpr (show (T : ℝ) ≤ U by exact_mod_cast htu)
  refine (div_le_iff₀ hB).mp ((hr T U hT htu).2.1.trans
    (mul_le_mul_of_nonneg_left ?_ hK.le))
  exact (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self 1 hζ.le)).trans
    ((Real.rpow_one _).le.trans ((div_le_iff₀ hp).mpr hu))

lemma loss {z D F M L A b v H m : ℝ} (hz : 1 ≤ z) (hb : 1 ≤ b) (hv : 0 ≤ v)
    (hh : 0 < H) (hC : 0 < C) (hm : 0 < m) (hL : 0 ≤ L)
    (hd : D ≤ L * b) (hf : F ≤ A * b)
    (hM : 2 * (A + C * L + m + v + 2) ≤ M) :
    2 * (z * F + C * D + m * b + v + 2 * z * b) ≤ H * (M * z * (b / H)) := by
  have hz0 := zero_lt_one.trans_le hz
  have hb0 := zero_lt_one.trans_le hb
  have hz1 := one_le_mul_of_one_le_of_one_le hz hb
  rw [← mul_div_assoc, mul_div_cancel₀ _ hh.ne']
  linarith only [mul_le_mul_of_nonneg_left hf hz0.le,
    mul_le_mul_of_nonneg_left hd hC.le,
    mul_le_mul_of_nonneg_right hz (show 0 ≤ C * L * b by positivity),
    mul_le_mul_of_nonneg_right hz (show 0 ≤ m * b by positivity),
    mul_le_mul_of_nonneg_right hz1 hv,
    mul_le_mul_of_nonneg_right hM (show 0 ≤ z * b by positivity)]

end TetrominoDeposition.Sh.UprightScales.Path

namespace TetrominoDeposition.Sh.UprightScales
open Graphical TetrominoDeposition.Sh.UprightScales.Path

universe u

/-- Q4f. The spatial union has two terms because the first exit of a
nearest-neighbour word is at a deterministic boundary site on either side. -/
theorem entirePath : EntirePath.{u} := by
  intro I g L ν V B h cap he ht hr
  obtain ⟨C,c,τ,hC,hc,ht⟩ := ht
  obtain ⟨K,k,ζ,hK,hk,hζ,hr⟩ := hr
  obtain ⟨m,A,hm,hm',hA,hA'⟩ := allowance hc hk C
  let M := max (6*C) (2 * (K * (1 + C*A) + C * (K*A) + m + g 0 + 2))
  have hM : 6 * C ≤ M := le_max_left _ _
  have hM' : 0 < M := lt_of_lt_of_le (by positivity) hM
  refine ⟨M,c,hM',hc,?_⟩
  intro Ω _ P _ N H T hT z hz
  let S : Time := ⟨A,zero_le_one.trans hA⟩ * T
  have eS : (S : ℝ) = A * T := rfl
  have ht0 : (0 : ℝ) < T := by exact_mod_cast (zero_lt_one.trans_le hT)
  have hts : T ≤ S := by
    change (T : ℝ) ≤ (S : ℝ)
    rw [eS]
    exact le_mul_of_one_le_left ht0.le hA
  have htu : T ≤ T + τ S := le_add_of_nonneg_right bot_le
  have hB := zero_lt_one.trans_le (he.2.1 T hT).1
  have hh := (he.2.1 T hT).2.1
  have hB' := zero_lt_one.trans_le (he.2.1 _ (hT.trans htu)).1
  have hh' := (he.2.1 _ (hT.trans htu)).2.1
  have hw : 4 * m * (B T / h T) ≤ Upright.Scale.reach B h S := by
    have hlow := (hr T S hT hts).2.2.1
    rw [eS,mul_div_cancel_right₀ _ ht0.ne'] at hlow
    exact (le_div_iff₀ (div_pos hB hh)).mp (hA'.trans hlow)
  obtain ⟨hst,_,hcon⟩ := ht S (hT.trans hts)
  have hu : ((T + τ S : Time) : ℝ) ≤ (1 + C*A) * T := by
    rw [eS] at hst
    rw [NNReal.coe_add]
    linarith only [hst]
  have hv := zero_le_one.trans V.speed
  have hR : 0 ≤ M * z * Upright.Scale.reach B h T := by
    unfold Upright.Scale.reach
    have hz0 := zero_lt_one.trans_le hz
    positivity
  refine (escape_bound I.1 H (ht T hT).2.1 hv hB hh hm hm' hw hcon
    (ht _ (hT.trans htu)).2.1 hB' hh' hz hR ?_).trans
    (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
  exact loss hz (he.2.1 T hT).1 hv hh hC (zero_lt_one.trans_le hm)
    (mul_nonneg hK.le (zero_le_one.trans hA))
    (scale hr hK hζ hT hB hts eS.le) (scale hr hK hζ hT hB htu hu) (le_max_right _ _)

end TetrominoDeposition.Sh.UprightScales
