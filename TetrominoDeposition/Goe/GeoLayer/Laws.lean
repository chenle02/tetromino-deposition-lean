/- Le Chen. L1 for T:goe-flat, geometric laws. -/
module

public import TetrominoDeposition.Goe.GeoLayerTarget
public import TetrominoDeposition.Goe.ExpArrayProof
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Measure
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

theorem geoLaw_prob {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : IsProbabilityMeasure (geoLaw s) := by
  constructor
  have e : HasSum (fun j : ℕ => (1 - s) * s ^ j) 1 := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - s)
    rwa [mul_inv_cancel₀ (by linarith)] at this
  have p : ∀ j : ℕ, 0 ≤ (1 - s) * s ^ j := fun j => mul_nonneg (by linarith) (pow_nonneg h0 j)
  simp only [geoLaw, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg p e.summable, e.tsum_eq, ENNReal.ofReal_one]

theorem geoStep_prob {a b : ℝ} (h : EdgeRatios a b) : IsProbabilityMeasure (geoStep a b) := by
  have := geoLaw_prob h.1.le h.2.1
  have := geoLaw_prob h.2.2.1.le h.2.2.2.1
  have m : Measurable fun p : ℝ × ℝ => p.1 - p.2 := by fun_prop
  exact ⟨by rw [geoStep, Measure.map_apply m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma fair_prob : IsProbabilityMeasure (geoLaw (1 / 2)) :=
  geoLaw_prob (by norm_num) (by norm_num)

namespace Layer

/-- Recording the signed difference and the smaller edge loses no information. -/
def coords : (ℕ × ℕ) ≃ (ℤ × ℕ) where
  toFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  invFun q := (q.1.toNat + q.2, (-q.1).toNat + q.2)
  left_inv := by rintro ⟨i,j⟩; apply Prod.ext <;> dsimp <;> omega
  right_inv := by rintro ⟨d,k⟩; apply Prod.ext <;> dsimp <;> omega

def mass (a b : ℝ) (d : ℤ) : ℝ :=
  2 * ((1-a) * a ^ d.toNat) * ((1-b) * b ^ (-d).toNat)

def marginal (a b : ℝ) : Measure ℝ :=
  Measure.sum fun d : ℤ => ENNReal.ofReal (mass a b d) • dirac (d : ℝ)

lemma atom {a b : ℝ} (h : EdgeRatios a b) (i j : ℕ) :
    ENNReal.ofReal ((1-a) * a ^ i) * ENNReal.ofReal ((1-b) * b ^ j) =
      ENNReal.ofReal (mass a b ((i : ℤ) - j)) *
        ENNReal.ofReal ((1-1/2) * (1/2) ^ min i j) := by
  obtain ⟨ha, ha', hb, hb', hab⟩ := h
  rw [← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr ha'.le) (pow_nonneg ha.le _)),
    ← ENNReal.ofReal_mul (by unfold mass; have := sub_pos.mpr ha'; have := sub_pos.mpr hb'; positivity)]
  congr 1
  unfold mass
  have eq := congrArg (fun x : ℝ => x ^ min i j) hab
  rw [mul_pow] at eq
  rw [← eq]
  have ea : a ^ ((i : ℤ) - j).toNat * a ^ min i j = a ^ i := by
    rw [← pow_add, show ((i : ℤ) - j).toNat + min i j = i by omega]
  have eb : b ^ (-((i : ℤ) - j)).toNat * b ^ min i j = b ^ j := by
    rw [← pow_add, show (-((i : ℤ) - j)).toNat + min i j = j by omega]
  conv_lhs => rw [← ea, ← eb]
  ring

lemma joint_mass {a b : ℝ} (h : EdgeRatios a b) :
    ((geoLaw a).prod (geoLaw b)).map split = (marginal a b).prod (geoLaw (1/2)) := by
  unfold geoLaw marginal
  rw [prod_sum, map_sum split_measurable.aemeasurable, prod_sum,
    ← sum_comp_equiv coords]
  congr 1
  funext p
  rcases p with ⟨i, j⟩
  simp only [Function.comp_apply, coords, Equiv.coe_fn_mk, prod_smul_left,
    prod_smul_right, dirac_prod_dirac, Measure.map_smul _ split_measurable.aemeasurable,
    map_dirac' split_measurable, smul_smul, split, Int.cast_sub, Int.cast_natCast,
    Nat.cast_min]
  rw [mul_comm, atom h, mul_comm]

end Layer

theorem geoSplit : GeoSplit := by
  intro a b h
  have := fair_prob
  have e := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map Prod.fst) (Layer.joint_mass h)
  simp only [map_map measurable_fst split_measurable, map_fst_prod, measure_univ, one_smul] at e
  change geoStep a b = Layer.marginal a b at e
  rw [e]
  exact Layer.joint_mass h

end TetrominoDeposition.Goe.Geo
