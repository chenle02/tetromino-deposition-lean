/-
Le Chen. C:goe-variance relative to the export of the constants. The export gives the
positivity and the uniqueness of D and Λ. Clause 7 of T:mix-order at q = 4 bounds the fourth
moments on the scale t^(1/3), so the first two moments converge with the law. Clause 1 gives
the positive lower bound. Conditional twice: on LineConstantsTarget, and on T:goe-flat, which
is the hypothesis FlatConvergence of FlatVarianceTarget. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Goe.VarianceTarget
import TetrominoDeposition.Goe.VarianceMoments
import TetrominoDeposition.Mix.MixOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

universe u

namespace VarianceClosure

/-! ### The flat heights as heights from the line of slope zero -/

/-- The left limit commutes with the embedding of the heights in the line. -/
lemma leftLim_cast {f : ℝ≥0 → ℕ} (hf : IsCadlag f) (t : ℝ≥0) :
    leftLim (fun s => (f s : ℝ)) t = (leftLim f t : ℕ) := by
  rcases eq_or_neBot (𝓝[<] t) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto
      ((continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).tendsto _ |>.comp
        (tendsto_leftLim_of_tendsto (hf.tendsto_nhdsLT t)))

/-- A flat trajectory is a trajectory from the line of slope zero. -/
lemma flat_line {n : ℤ → ℝ≥0 → ℕ} {b : ℤ × ℕ → Bool} {h : ℤ → ℝ≥0 → ℕ} (hp : FlatPath n b h) :
    Mix.LinePath n b 0 fun i t => (h i t : ℝ) := by
  intro i
  obtain ⟨h0, hc, hq, hr⟩ := hp i
  refine ⟨by simp [h0], hc.continuous_comp (g := fun n : ℕ => (n : ℝ))
    continuous_of_discreteTopology, fun s t hst e => congrArg _ (hq s t hst e),
    fun t ht hl => ?_⟩
  have e : h i t = _ := hr t ht hl
  rw [leftLim_cast (hp (i - 1)).2.1, leftLim_cast hc, leftLim_cast (hp (i + 1)).2.1]
  change (h i t : ℝ) = _
  rw [e, Mix.realUpdate]
  split_ifs <;> push_cast <;> rfl

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {N : S → ℤ → ℝ≥0 → ℕ} {B : S → ℤ × ℕ → Bool} {H : S → ℤ → ℝ≥0 → ℕ}

/-- The flat solution is a version of the heights from the line of slope zero. -/
lemma flat_heights (hH : FlatSolution P N B H) :
    Mix.LineHeights P N B 0 fun ω i t => (H ω i t : ℝ) :=
  ⟨fun i t => measurable_from_top.comp (hH.1 i t).1, hH.2.mono fun _ hω => flat_line hω.2.1⟩

/-! ### The fourth moment about the speed -/

/-- A bound on the L⁴ norm is a bound on the fourth moment. -/
lemma fourth {Y : S → ℝ} (hY : MemLp Y (ENNReal.ofReal 4) P) {A : ℝ}
    (h : (eLpNorm Y (ENNReal.ofReal 4) P).toReal ≤ A) :
    Integrable (fun ω => Y ω ^ 4) P ∧ ∫ ω, Y ω ^ 4 ∂P ≤ A ^ 4 := by
  have p0 : ENNReal.ofReal 4 ≠ 0 := by simp
  have hr : (ENNReal.ofReal 4).toReal = 4 := ENNReal.toReal_ofReal (by norm_num)
  have e (x : ℝ) : ‖x‖ ^ (4 : ℝ) = x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      Even.pow_abs (by decide)]
  have hi := hY.integrable_norm_rpow p0 ENNReal.ofReal_ne_top
  simp only [hr, e] at hi
  refine ⟨hi, ?_⟩
  have n0 : 0 ≤ ∫ ω, Y ω ^ 4 ∂P := integral_nonneg fun ω => by positivity
  rw [hY.eLpNorm_eq_integral_rpow_norm p0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal
    (by positivity)] at h
  simp only [hr, e] at h
  calc ∫ ω, Y ω ^ 4 ∂P = ((∫ ω, Y ω ^ 4 ∂P) ^ (((4 : ℕ) : ℝ)⁻¹)) ^ 4 :=
        (Real.rpow_inv_natCast_pow n0 (by norm_num)).symm
    _ ≤ A ^ 4 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 4
        simpa using h

/-- Clause 7 at q = 4 in physical time: the fourth moment of H_t(0) - v(0) t is at most a
constant times t^(4/3). -/
lemma fourth_moment {α : unitInterval} (hα : 0 < (α : ℝ)) {v : ℝ → ℝ}
    (hv : Mix.PhysicalSpeed.{u} α v) {S : Type u} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → ℤ → ℝ≥0 → ℕ} {B : S → ℤ × ℕ → Bool}
    (hm : MarkedClocks α P N B) {H : S → ℤ → ℝ≥0 → ℕ} (hH : FlatSolution P N B H) :
    ∃ M : ℝ, ∀ᶠ t : ℝ≥0 in atTop,
      Integrable (fun ω => ((H ω 0 t : ℝ) - v 0 * t) ^ 4) P ∧
      ∫ ω, ((H ω 0 t : ℝ) - v 0 * t) ^ 4 ∂P ≤ M * ((t : ℝ) ^ (1 / 3 : ℝ)) ^ 4 := by
  obtain ⟨-, c, C, s₀, h₀, -, -, -, -, -, -, -, -, -, -, c7⟩ := Mix.mixOrder.{u}
  obtain ⟨lo, hi, -, -, at_α⟩ := c7 4 (by norm_num)
  obtain ⟨g, hg, norms⟩ := at_α α
  set d := √(α : ℝ) with hd
  have d0 : 0 < d := Real.sqrt_pos.2 hα
  let e := unitInterval.toNNReal α
  have he : (e : ℝ) = α := rfl
  have e0 : 0 < e := NNReal.coe_pos.1 hα
  let G : S → ℝ≥0 → ℝ := fun ω s => d * (H ω 0 (s / e) : ℝ) - d * (1 - α) * s / α
  have hG : Mix.IsScore α 0 P G := .inl ⟨hα, N, B, fun ω i t => (H ω i t : ℝ), hm, by
    rw [zero_div]
    exact flat_heights hH, fun _ _ => rfl⟩
  -- the two speeds
  have speed : (α : ℝ) * g 0 = d * v 0 - d * (1 - α) := by
    have l1 := (hg 0 S P G hG).2
    obtain ⟨hi0, l2⟩ := hv 0 S P N B hm _ (flat_heights hH)
    have ht : Tendsto (fun s : ℝ≥0 => s / e) atTop atTop := tendsto_id.atTop_div_const e0
    have l3 := (((l2.comp ht).const_mul (d / α)).sub_const (d * (1 - α) / α))
    have := tendsto_nhds_unique l3 (l1.congr' ?_)
    · rw [← this]
      field_simp
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with s hs
    have hs' : (0 : ℝ) < s := hs
    have : ∫ ω, G ω s ∂P = d * ∫ ω, (H ω 0 (s / e) : ℝ) ∂P - d * (1 - α) * s / α := by
      simp only [G]
      rw [integral_sub ((hi0 _).const_mul d) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [this]
    simp only [comp_apply, NNReal.coe_div, he]
    field_simp
  refine ⟨(d⁻¹ * (hi * (α : ℝ) ^ (1 / 3 : ℝ))) ^ 4, ?_⟩
  have ht : Tendsto (fun t : ℝ≥0 => ((e * t : ℝ≥0) : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 (tendsto_id.const_mul_atTop e0)
  filter_upwards [ht.eventually_ge_atTop s₀] with t hst
  obtain ⟨hY, -, up⟩ := norms S P G hG (e * t) hst _ (.inr rfl)
  obtain ⟨i4, b4⟩ := fourth hY up
  have eY (ω : S) : (H ω 0 t : ℝ) - v 0 * t = d⁻¹ * (G ω (e * t) - ((e * t : ℝ≥0) : ℝ) * g 0) := by
    simp only [G]
    rw [mul_div_cancel_left₀ _ e0.ne', NNReal.coe_mul, he]
    have : (α : ℝ) * t * g 0 = t * (d * v 0 - d * (1 - α)) := by rw [← speed]; ring
    rw [this]
    field_simp
    ring
  simp only [eY, mul_pow]
  refine ⟨i4.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left b4 (by positivity)).trans (le_of_eq ?_)
  rw [NNReal.coe_mul, he, Real.mul_rpow hα.le t.coe_nonneg]
  ring

/-! ### The lower bound -/

/-- The lower bound of Clause 1 on the scale t^(2/3). -/
lemma lower_scale {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (1 + a) ^ (-(1 / 3) : ℝ) ≤ t ^ (-(2 / 3) : ℝ) * (t * (1 + a * t) ^ (-(1 / 3) : ℝ)) := by
  have t0 : 0 < t := by linarith
  have h1 : ((1 + a) * t) ^ (-(1 / 3) : ℝ) ≤ (1 + a * t) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have h2 : t ^ (-(2 / 3) : ℝ) * (t * t ^ (-(1 / 3) : ℝ)) = 1 := by
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add t0, ← Real.rpow_add t0]
    norm_num
  calc (1 + a) ^ (-(1 / 3) : ℝ)
      = t ^ (-(2 / 3) : ℝ) * (t * ((1 + a) * t) ^ (-(1 / 3) : ℝ)) := by
        rw [Real.mul_rpow (by positivity) t0.le]
        linear_combination -(1 + a) ^ (-(1 / 3) : ℝ) * h2
    _ ≤ _ := by gcongr

/-- The two forms of the constant in the corollary. -/
lemma constant_eq {x : ℝ} (hx : 0 ≤ x) :
    (x / 8) ^ (2 / 3 : ℝ) = ((x / 2) ^ (1 / 3 : ℝ)) ^ 2 * (4 : ℝ) ^ (-(2 / 3) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num), show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = 2 / 3 by norm_num,
    ← Real.mul_rpow (by positivity) (by norm_num)]
  congr 1
  ring

end VarianceClosure

open VarianceClosure VarianceMoments

/-- **C:goe-variance in conditional form, from the export of the constants.** -/
theorem flatVariance : LineConstantsTarget.{u} → FlatVarianceTarget.{u} := by
  intro E α hα v D Λ hv hD hΛ S _ P _ N B hm H hH ρ _ conv L
  -- the constants are those of the export, so they are positive
  obtain ⟨D0, Λ0⟩ : 0 < D ∧ 0 < Λ := by
    obtain ⟨-, v', b, σ, _, D', Λ', bc, uD, uΛ, -⟩ := E α hα
    obtain rfl := uD D hD
    obtain rfl := uΛ Λ hΛ
    exact ⟨bc.2.2.2.2.1, bc.2.2.2.2.2.2.1⟩
  have x0 : 0 < Λ * (D : ℝ) ^ 2 := mul_pos Λ0 (pow_pos (NNReal.coe_pos.2 D0) 2)
  set a := flatScale D Λ with ha
  have a0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  -- Clause 1
  obtain ⟨-, c, C, s₀, h₀, c0, -, -, -, c1, -⟩ := Mix.mixOrder.{u}
  have var (t : ℝ≥0) := c1 α S P N B hm H hH t
  have L2 (t : ℝ≥0) : MemLp (fun ω => (H ω 0 t : ℝ)) 2 P := (var t).1
  -- the normalised height
  set Z : ℝ≥0 → S → ℝ := fun t ω =>
    ((H ω 0 t : ℝ) - v 0 * (t : ℝ)) / (a * (t : ℝ) ^ (1 / 3 : ℝ)) with hZ
  set V : ℝ → ℝ := fun x => (4 : ℝ) ^ (-(1 / 3) : ℝ) * x with hV
  have law : TendstoInDistribution Z atTop V (fun _ => P) ρ := conv
  have LZ (t : ℝ≥0) : MemLp (Z t) 2 P := by
    simp only [hZ, div_eq_mul_inv]
    exact ((L2 t).sub (memLp_const _)).mul_const _
  obtain ⟨M, hM⟩ := fourth_moment hα hv hm hH
  have four : ∀ᶠ t in atTop, Integrable (fun ω => Z t ω ^ 4) P ∧
      ∫ ω, Z t ω ^ 4 ∂P ≤ M / a ^ 4 := by
    filter_upwards [hM, eventually_gt_atTop 0] with t ht t0
    have r0 : 0 < (t : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos t0 _
    simp only [hZ, div_pow]
    refine ⟨ht.1.div_const _, ?_⟩
    rw [integral_div, div_le_iff₀ (by positivity)]
    refine ht.2.trans (le_of_eq ?_)
    field_simp
  -- the first two moments converge
  obtain ⟨LV, m1⟩ := mean_limit law (M := 1 + M / a ^ 4) <| by
    filter_upwards [four] with t ht
    refine ⟨LZ t, ?_⟩
    calc ∫ ω, Z t ω ^ 2 ∂P ≤ ∫ ω, (1 + Z t ω ^ 4) ∂P :=
          integral_mono (LZ t).integrable_sq ((integrable_const _).add ht.1) fun ω => by
            nlinarith [sq_nonneg (Z t ω ^ 2 - 1), sq_nonneg (Z t ω ^ 2)]
      _ = 1 + ∫ ω, Z t ω ^ 4 ∂P := by
          rw [integral_add (integrable_const _) ht.1]
          simp
      _ ≤ _ := by linarith [ht.2]
  obtain ⟨-, m2⟩ := mean_limit (law.continuous_comp (g := fun x => x ^ 2) (by fun_prop))
    (M := M / a ^ 4) <| by
    filter_upwards [four] with t ht
    have e (ω : S) : ((fun x : ℝ => x ^ 2) ∘ Z t) ω ^ 2 = Z t ω ^ 4 := by
      simp only [comp_apply]
      ring
    refine ⟨(memLp_two_iff_integrable_sq
      ((continuous_pow 2).comp_aestronglyMeasurable (LZ t).aestronglyMeasurable)).2 ?_, ?_⟩
    · exact ht.1.congr (.of_forall fun ω => (e ω).symm)
    · simpa only [e] using ht.2
  have vlim : Tendsto (fun t => variance (Z t) P) atTop (𝓝 (variance V ρ)) := by
    rw [variance_eq_sub LV]
    simp only [fun t => variance_eq_sub (LZ t)]
    exact m2.sub (m1.pow 2)
  -- the limit law
  have k0 : (0 : ℝ) < (4 : ℝ) ^ (-(1 / 3) : ℝ) := by positivity
  have Lρ : MemLp id 2 ρ := by
    refine (LV.const_mul ((4 : ℝ) ^ (-(1 / 3) : ℝ))⁻¹).ae_eq (.of_forall fun x => ?_)
    simp only [hV, id]
    field_simp
  have eV : variance V ρ = (4 : ℝ) ^ (-(2 / 3) : ℝ) * variance id ρ := by
    have : variance V ρ = ((4 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * variance id ρ :=
      variance_const_mul _ id ρ
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have eL : L = a ^ 2 * (4 : ℝ) ^ (-(2 / 3) : ℝ) * variance id ρ := by
    change (Λ * (D : ℝ) ^ 2 / 8) ^ (2 / 3 : ℝ) * variance id ρ = _
    rw [constant_eq x0.le, ha, flatScale]
  -- the variance of the height
  have lim : Tendsto (fun t : ℝ≥0 => (t : ℝ) ^ (-(2 / 3) : ℝ) *
      variance (fun ω => (H ω 0 t : ℝ)) P) atTop (𝓝 L) := by
    rw [eL, mul_assoc, ← eV]
    refine (vlim.const_mul (a ^ 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t t0
    have t0' : (0 : ℝ) < t := t0
    have r0 : 0 < (t : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos t0' _
    have e : Z t = fun ω => (a * (t : ℝ) ^ (1 / 3 : ℝ))⁻¹ * ((H ω 0 t : ℝ) - v 0 * t) := by
      funext ω
      simp only [hZ, div_eq_inv_mul]
    have e2 : (t : ℝ) ^ (-(2 / 3) : ℝ) = (((t : ℝ) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul t0'.le, ← Real.rpow_neg t0'.le]
      norm_num
    rw [e, variance_const_mul, variance_sub_const (L2 t).aestronglyMeasurable, e2]
    field_simp
  refine ⟨Lρ, L2, lim, eL, ?_⟩
  -- the lower bound
  refine lt_of_lt_of_le (mul_pos c0 (Real.rpow_pos_of_pos
    (by linarith : (0 : ℝ) < 1 + α) (-(1 / 3)))) (ge_of_tendsto lim ?_)
  filter_upwards [eventually_ge_atTop 1] with t t1
  have t1' : (1 : ℝ) ≤ t := t1
  calc c * (1 + (α : ℝ)) ^ (-(1 / 3) : ℝ)
      ≤ c * ((t : ℝ) ^ (-(2 / 3) : ℝ) * (t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ))) :=
        mul_le_mul_of_nonneg_left (lower_scale hα.le t1') c0.le
    _ = (t : ℝ) ^ (-(2 / 3) : ℝ) * (c * (t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (var t).2.1 (by positivity)

end TetrominoDeposition.Goe
