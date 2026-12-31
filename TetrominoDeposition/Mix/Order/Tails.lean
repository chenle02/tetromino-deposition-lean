/-
Le Chen. Third part of the proof: the slopes, the deficit, the tail and
the norms at every positive fraction. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Order.Scores
import TetrominoDeposition.Mix.Merge
import TetrominoDeposition.Cell.FlatClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Order

open Ages (Diagram)

universe u

/-! ### Norms from an exponential tail -/

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
  {q : ℝ}

/-- An exponential tail bounds the norm of order q. The bound depends on c, C and q only. -/
lemma norm_of_tail {c C : ℝ} (hc : 0 < c) (hq : 1 ≤ q) : ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ},
      AEStronglyMeasurable Z P →
      (∀ a : ℝ, 0 < a → P.real {ω | a < |Z ω|} ≤ C * Real.exp (-c * a)) →
      MemLp Z (ENNReal.ofReal q) P ∧ (eLpNorm Z (ENNReal.ofReal q) P).toReal ≤ K := by
  have hq0 : 0 < q := by linarith
  let I : ℝ≥0∞ := ENNReal.ofReal q *
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (|C| * (t ^ (q - 1) * Real.exp (-c * t ^ (1:ℝ))))
  have hI : I < ∞ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hc).const_mul
      |C|).lintegral_lt_top
  refine ⟨(I ^ (1 / q)).toReal + 1, by positivity, ?_⟩
  intro Ω _ P _ Z hZ tail
  have p0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have key : ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P ≤ I := by
    calc ∫⁻ ω, ‖Z ω‖ₑ ^ q ∂P = ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ q) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      _ = ENNReal.ofReal q * ∫⁻ t in Ioi (0:ℝ), P {ω | t < |Z ω|} * ENNReal.ofReal (t ^ (q - 1)) :=
          lintegral_rpow_eq_lintegral_meas_lt_mul P (.of_forall fun _ => abs_nonneg _)
            (continuous_abs.measurable.comp_aemeasurable hZ.aemeasurable) hq0
      _ ≤ I := by
          refine mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall ?_)) _
          intro t ht
          have ht0 : (0:ℝ) < t := ht
          have a : P {ω | t < |Z ω|} ≤ ENNReal.ofReal (|C| * Real.exp (-c * t)) := by
            rw [← ofReal_measureReal]
            refine ENNReal.ofReal_le_ofReal ((tail t ht0).trans ?_)
            gcongr
            exact le_abs_self C
          refine (mul_le_mul_left a _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_one]
          congr 1
          ring
  have e : eLpNorm Z (ENNReal.ofReal q) P ≤ I ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 ENNReal.ofReal_ne_top hZ,
      ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_le_rpow key (by positivity)
  have t : I ^ (1 / q) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hI.ne
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero p0).2 (e.trans_lt t), ?_⟩
  linarith [ENNReal.toReal_mono t.ne e]

/-- The first moment is at most the norm of order q ≥ 1. -/
lemma first_le (hq : 1 ≤ q) (h : MemLp Y (ENNReal.ofReal q) P) :
    ∫ ω, |Y ω| ∂P ≤ (eLpNorm Y (ENNReal.ofReal q) P).toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have e : ∫ ω, |Y ω| ∂P = (eLpNorm Y 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable]
    rfl
  rw [e]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h1)

/-- The norms about the mean and about zero, from the tail of Y at the scale b, the mean absolute
deviation and the mean. -/
lemma both_norms {c C l : ℝ} (hc : 0 < c) (hq : 1 ≤ q) :
    ∃ K : ℝ, l ≤ K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Y : Ω → ℝ} {b : ℝ}, 0 < b → AEStronglyMeasurable Y P →
      (∀ a : ℝ, 0 < a → P.real {ω | a * b < |Y ω|} ≤ C * Real.exp (-c * a)) →
      l * b ≤ |∫ ω, Y ω ∂P| → l * b ≤ ∫ ω, |Y ω - ∫ ω, Y ω ∂P| ∂P →
      ∀ x : ℝ, x = ∫ ω, Y ω ∂P ∨ x = 0 →
        MemLp (fun ω => Y ω - x) (ENNReal.ofReal q) P ∧
        l * b ≤ (eLpNorm (fun ω => Y ω - x) (ENNReal.ofReal q) P).toReal ∧
        (eLpNorm (fun ω => Y ω - x) (ENNReal.ofReal q) P).toReal ≤ K * b := by
  obtain ⟨K, hK, use⟩ := norm_of_tail (C := C) hc hq
  refine ⟨max l (2 * K), le_max_left _ _, ?_⟩
  intro Ω _ P _ Y b hb hY tail hm hd x hx
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  obtain ⟨m, u⟩ := use (P := P) (Z := b⁻¹ • Y) (hY.const_smul _) fun a ha => by
    refine le_trans (le_of_eq ?_) (tail a ha)
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hb]
    rw [lt_inv_mul_iff₀ hb, mul_comm]
  have eY : Y = b • (b⁻¹ • Y) := by rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have mY : MemLp Y (ENNReal.ofReal q) P := by rw [eY]; exact m.const_smul b
  have uY : (eLpNorm Y (ENNReal.ofReal q) P).toReal ≤ K * b := by
    rw [eY, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, abs_of_pos hb,
      mul_comm]
    exact mul_le_mul_of_nonneg_right u hb.le
  have mean : |∫ ω, Y ω ∂P| ≤ K * b :=
    (abs_integral_le_integral_abs.trans (first_le hq mY)).trans uY
  have b2 : K * b ≤ max l (2 * K) * b :=
    mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hb.le
  rcases hx with rfl | rfl
  · have mc := memLp_const (μ := P) (p := ENNReal.ofReal q) (∫ ω, Y ω ∂P)
    have mD : MemLp (fun ω => Y ω - ∫ ω, Y ω ∂P) (ENNReal.ofReal q) P := mY.sub mc
    refine ⟨mD, hd.trans (first_le hq mD), ?_⟩
    have tri := eLpNorm_sub_le (f := Y) (g := fun _ => ∫ ω, Y ω ∂P) (μ := P) h1
    have p0 : ENNReal.ofReal q ≠ 0 := (one_pos.trans_le h1).ne'
    have ec : (eLpNorm (fun _ : Ω => ∫ ω, Y ω ∂P) (ENNReal.ofReal q) P).toReal =
        |∫ ω, Y ω ∂P| := by
      rw [eLpNorm_const _ p0 (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow,
        mul_one, toReal_eNorm, Real.norm_eq_abs]
    have t := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mY.eLpNorm_ne_top, mc.eLpNorm_ne_top⟩) tri
    rw [ENNReal.toReal_add mY.eLpNorm_ne_top mc.eLpNorm_ne_top, ec] at t
    refine (t.trans (add_le_add uY mean)).trans ?_
    calc K * b + K * b = 2 * K * b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hb.le
  · simp only [sub_zero]
    exact ⟨mY, hm.trans (abs_integral_le_integral_abs.trans (first_le hq mY)), uY.trans b2⟩

end Norms

/-! ### The clauses at a positive fraction -/

/-- Clause 3 at α > 0 from the quadratic bounds of G5. -/
theorem gain_at (hQ : UniformQuadratic.{u}) : ∃ c C h : ℝ, 0 < c ∧ 0 < h ∧
    ∀ α : unitInterval, 0 < (α : ℝ) → SpeedGainAt.{u} α c C h := by
  obtain ⟨l, U, h, hl, -, hh, Q⟩ := hQ
  refine ⟨l, U, h, hl, hh, fun α hα => ?_⟩
  obtain ⟨g, hg, sp⟩ := speed_at.{u} hα
  obtain ⟨-, -, h'⟩ := Cell.flatConstruction.{u}
  obtain ⟨S, m, P, hP, N, B, hm⟩ := (h' α).1
  have e := sp S ⟨α, hα, P, hP, N, B, hm⟩ rfl
  refine ⟨g, hg, fun v hv => ?_⟩
  rw [← e]
  exact (Q S ⟨α, hα, P, hP, N, B, hm⟩).1 v hv

/-- What the flat score of a diagram satisfies from one common age on, at the scale s^(1/3): the
deficit, the mean absolute deviation and the tail about s g(0). -/
def FlatBounds (c C s₀ : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
    let b := s ^ (1 / 3 : ℝ)
    (c * b ≤ s * X.speed 0 - X.mean s 0 ∧ s * X.speed 0 - X.mean s 0 ≤ C * b) ∧
    (c * b ≤ X.fluct s 0 ∧ X.fluct s 0 ≤ C * b) ∧
    ∀ a : ℝ, 0 < a →
      X.law.real {ω | a * b < |X.score 0 s 0 0 ω - s * X.speed 0|} ≤ C * Real.exp (-c * a)

/-- The scale is of the order of s^(1/3), by the cube. -/
lemma scale_root {l U s A : ℝ} (hl : 0 < l) (hU : 0 < U) (hs : 0 < s) (hA : 0 < A)
    (h : l * s ≤ A ^ 3 ∧ A ^ 3 ≤ U * s) :
    l ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) ≤ A ∧ A ≤ U ^ (1 / 3 : ℝ) * s ^ (1 / 3 : ℝ) := by
  have e : (A ^ 3) ^ (1 / 3 : ℝ) = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  rw [← Real.mul_rpow hl.le hs.le, ← Real.mul_rpow hU.le hs.le, ← e]
  constructor <;> refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num) <;>
    simp only [h.1, h.2]

/-- **The three bounds from the inputs**, with one first age for all fractions. -/
theorem flat_bounds (hS : UniformScale.{u}) (hK : UniformCube.{u}) (hV : UniformDeviation.{u})
    (hD : UniformDisplacement.{u}) (hL : UniformLoss.{u}) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧ FlatBounds.{u} c C s₀ := by
  obtain ⟨_, _, s1, _, _, h1, S1⟩ := hS
  obtain ⟨l, U, s2, hl, hlU, h2, S2⟩ := hK
  obtain ⟨c3, D3, s3, hc3, hD3, h3, S3⟩ := hV
  obtain ⟨_, c4, C4, _, hc4, hC4, S4⟩ := hD
  obtain ⟨c5, C5, _, _, s5, hc5, hC5, _, _, h5, S5⟩ := hL
  have hU := hl.trans_le hlU
  let L := l ^ (1 / 3 : ℝ)
  let V := U ^ (1 / 3 : ℝ)
  have hL0 : 0 < L := Real.rpow_pos_of_pos hl _
  have hV0 : 0 < V := Real.rpow_pos_of_pos hU _
  have hC5' : 0 < C5 := by linarith
  refine ⟨min (min (c5 * L) (c3 * L)) (c4 / V), max (max (C5 * V) (D3 * V)) C4,
    max (max s1 s2) (max s3 s5), by positivity, by positivity,
    h1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro S _ X s hs
  have t1 : s1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have t2 : s2 ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have t3 : s3 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have t5 : s5 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs1 : 1 ≤ s := h1.trans t1
  have hs0 : 0 < s := by linarith
  obtain ⟨A, hA, -⟩ := (S1 S X s t1).1
  have hA0 : 0 < A := one_pos.trans_le hA.1
  obtain ⟨lo, hi⟩ := scale_root hl hU hs0 hA0 (S2 S X s A t2 hA)
  let b := s ^ (1 / 3 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos hs0 _
  change L * b ≤ A at lo
  change A ≤ V * b at hi
  obtain ⟨-, f1, f2, f3⟩ := S3 S X s A t3 hA
  obtain ⟨⟨d1, d2⟩, -⟩ := S5 S X s A t5 hA
  change c5 * A ≤ s * X.speed 0 - X.mean s 0 at d1
  change s * X.speed 0 - X.mean s 0 ≤ C5 * A at d2
  have low {k x : ℝ} (hk : 0 < k) (h : k * A ≤ x) : k * L * b ≤ x := by
    refine le_trans ?_ h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left lo hk.le
  have high {k x : ℝ} (hk : 0 < k) (h : x ≤ k * A) : x ≤ k * V * b := by
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hk.le
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · exact widen ((min_le_left _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_left _ _)) hb.le ⟨low hc5 d1, high hC5' d2⟩
  · exact widen ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_left _ _)) hb.le ⟨low hc3 f1, high hD3 (f2.trans f3)⟩
  · have T := (((S4 S X s A hs1 hA).2 s hs0.le le_rfl).1 (a / V) (div_pos ha hV0)).1
    have sub : {ω | a * b < |X.score 0 s 0 0 ω - s * X.speed 0|} ⊆
        {ω | a / V * A < |X.score 0 s 0 0 ω - s * X.speed 0|} := by
      intro ω hω
      rw [mem_ofPred_eq] at hω ⊢
      refine lt_of_le_of_lt ?_ hω
      calc a / V * A ≤ a / V * (V * b) := by gcongr
        _ = a * b := by field_simp
    refine (measureReal_mono sub).trans (T.trans ?_)
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_right (min_le_right (min (c5 * L) (c3 * L)) (c4 / V)) ha.le
    calc -(c4 * (a / V)) = -(c4 / V * a) := by ring
      _ ≤ -(min (min (c5 * L) (c3 * L)) (c4 / V) * a) := neg_le_neg this
      _ = _ := by ring

variable {α : unitInterval} {c C s₀ : ℝ}

/-- A score at slope zero has the moments and the tail of the diagram's. -/
lemma flat_read (hα : 0 < (α : ℝ)) (k : FlatBounds.{u} c C s₀) {g : ℝ → ℝ}
    (sp : ∀ (S : Type u) [MeasurableSpace S] (X : Diagram S), X.α = α → X.speed = g)
    {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {G : S → ℝ≥0 → ℝ}
    (hG : IsScore α 0 P G) {s : ℝ≥0} (hs : s₀ ≤ s) :
    let m := ∫ ω, G ω s ∂P
    let b := (s : ℝ) ^ (1 / 3 : ℝ)
    Integrable (fun ω => G ω s) P ∧ (c * b ≤ s * g 0 - m ∧ s * g 0 - m ≤ C * b) ∧
    (c * b ≤ ∫ ω, |G ω s - m| ∂P ∧ ∫ ω, |G ω s - m| ∂P ≤ C * b) ∧
    ∀ a : ℝ, 0 < a → P.real {ω | a * b < |G ω s - s * g 0|} ≤ C * Real.exp (-c * a) := by
  obtain ⟨X, hX, rfl, e⟩ := score_at hα hG
  have at_age : (fun ω => G ω s) =ᵐ[X.law] X.score 0 s 0 0 := by
    filter_upwards [e] with ω h using h s
  have em : ∫ ω, G ω s ∂X.law = X.mean s 0 := integral_congr_ae at_age
  have ef : ∫ ω, |G ω s - X.mean s 0| ∂X.law = X.fluct s 0 := by
    refine integral_congr_ae ?_
    filter_upwards [at_age] with ω h
    rw [h]
  obtain ⟨k1, k2, k3⟩ := k S X s hs
  rw [sp S X hX] at k1 k3
  dsimp only
  rw [em, ef]
  refine ⟨(score_int X 0 s.2).congr at_age.symm, k1, k2, fun a ha => ?_⟩
  refine le_trans (le_of_eq (measureReal_congr ?_)) (k3 a ha)
  filter_upwards [at_age] with ω h
  have h : G ω s = X.score 0 s 0 0 ω := h
  change a * (s : ℝ) ^ (1 / 3 : ℝ) < |G ω s - s * g 0| ↔
    a * (s : ℝ) ^ (1 / 3 : ℝ) < |X.score 0 s 0 0 ω - s * g 0|
  rw [h]

/-- Clause 5 at α > 0. -/
theorem deficit_at (hα : 0 < (α : ℝ)) (k : FlatBounds.{u} c C s₀) :
    DeficitAt.{u} α c C s₀ := by
  obtain ⟨g, hg, sp⟩ := speed_at.{u} hα
  refine ⟨g, hg, fun S _ P _ G hG s hs => ?_⟩
  obtain ⟨-, a, b, -⟩ := flat_read hα k sp hG hs
  exact ⟨a, b⟩

/-- Clause 6 at α > 0. -/
theorem tail_at (hα : 0 < (α : ℝ)) (k : FlatBounds.{u} c C s₀) :
    ScoreTailAt.{u} α c C s₀ := by
  obtain ⟨g, hg, sp⟩ := speed_at.{u} hα
  exact ⟨g, hg, fun S _ P _ G hG s hs => (flat_read hα k sp hG hs).2.2.2⟩

/-- **Clause 7 at every α > 0**, with constants after q and before the fraction. -/
theorem norm_at (hc : 0 < c) (h1 : 1 ≤ s₀) (k : FlatBounds.{u} c C s₀) (q : ℝ) (hq : 1 ≤ q) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ScoreNormAt.{u} α q lo hi s₀ := by
  obtain ⟨K, hK, use⟩ := both_norms (C := C) (l := c) hc hq
  refine ⟨c, K, hc, hK, fun α hα => ?_⟩
  obtain ⟨g, hg, sp⟩ := speed_at.{u} hα
  refine ⟨g, hg, fun S _ P _ G hG s hs x hx => ?_⟩
  obtain ⟨i, d, f, t⟩ := flat_read hα k sp hG hs
  have hs0 : (0:ℝ) < s := by linarith
  have eY : ∫ ω, (G ω s - s * g 0) ∂P = (∫ ω, G ω s ∂P) - s * g 0 := by
    rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  have := use (P := P) (Y := fun ω => G ω s - s * g 0) (Real.rpow_pos_of_pos hs0 (1 / 3 : ℝ))
    (i.aestronglyMeasurable.sub aestronglyMeasurable_const) t
    (by rw [eY, abs_sub_comm]; exact d.1.trans (le_abs_self _))
    (by rw [eY]; simpa only [sub_sub_sub_cancel_right] using f.1) (x - s * g 0)
    (by rw [eY]; exact hx.imp (fun h => by rw [h]) fun h => by rw [h, sub_self])
  simpa only [sub_sub_sub_cancel_right] using this

end TetrominoDeposition.Mix.Order
