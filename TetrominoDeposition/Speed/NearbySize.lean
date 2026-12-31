/-
Le Chen. Sizes for A1c NearbySlopes: for m(j) = E|Z_j^0(0)| = `affineMean`, E|Z_t^0(0)| ≤ K
biasScale(t) at every duration t ≥ 0 (t < 1 included), so the records a(s) and the horizon
D(T) are finite, and 1 ≤ D(T). Inputs: `Cell.scoreConcentration` (exponential moments) and
`Cell.scoreDeficit`.
-/
module

public import TetrominoDeposition.Speed.NearbyTarget
public import TetrominoDeposition.Speed.AffineTimesBasic
public import TetrominoDeposition.Cell.ConcentrationClosure
public import TetrominoDeposition.Cell.DeficitClosure
public import TetrominoDeposition.Cell.BiasScale
public import TetrominoDeposition.Cell.DurationChange
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Speed

open Graphical Cell

lemma biasScale_mono {t t' : Time} (h : t ≤ t') : biasScale t ≤ biasScale t' := by
  unfold biasScale
  apply Real.sqrt_le_sqrt
  have ht : (t : ℝ) ≤ t' := h
  have h0 : (0 : ℝ) ≤ t := t.2
  exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
    (Real.log_nonneg (by linarith)) (by linarith)

/-- biasScale(t) ≤ 3 t^{3/4} for t ≥ 1. -/
lemma biasScale_le_rpow {t : Time} (ht : 1 ≤ (t : ℝ)) :
    biasScale t ≤ 3 * (t : ℝ) ^ ((3 : ℝ) / 4) := by
  have t0 : (0 : ℝ) < t := by linarith
  unfold biasScale
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e1 : (3 * (t : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 9 * ((t : ℝ) * Real.sqrt t) := by
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul t0.le,
      Real.sqrt_eq_rpow,
      show (3 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add t0,
      Real.rpow_one]
    norm_num
  rw [e1]
  have hl : Real.log (2 + t) ≤ (2 + (t : ℝ)) ^ ((1 : ℝ) / 2) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow, div_div_eq_mul_div, div_one] at hl
  have hs : Real.sqrt (2 + t) ≤ 2 * Real.sqrt t := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  calc (1 + (t : ℝ)) * Real.log (2 + t) ≤ (2 * t) * (4 * Real.sqrt t) :=
        mul_le_mul (by linarith) (by linarith) hlog0 (by linarith)
    _ ≤ 9 * ((t : ℝ) * Real.sqrt t) := by nlinarith [mul_nonneg t0.le hst]

/-- √(1 + t) ≤ 2 biasScale(t), since log(2 + t) ≥ log 2 ≥ 1/4. -/
lemma sqrt_le_biasScale (t : Time) : Real.sqrt (1 + t) ≤ 2 * biasScale t := by
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith [biasScale_pos t], ?_⟩
  rw [mul_pow, biasScale_square]
  have h0 : (0 : ℝ) ≤ t := t.2
  have hl : (1 : ℝ) / 4 ≤ Real.log (2 + t) :=
    le_trans (by norm_num) (le_trans Real.log_two_gt_d9.le
      (Real.log_le_log (by norm_num) (by linarith)))
  nlinarith

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {α : unitInterval}

/-- E|score − mean| ≤ 12 G √(1 + t) from the exponential moments at
θ = 1/(2 G √(1 + t)), G = `gainBound α U`. -/
lemma centred_abs_le (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) {U u : ℝ} (hU : 0 ≤ U)
    (hu : |u| ≤ U) (z : ℤ) (t : Time) :
    ∫ ω, |scoreFromZero N (marks ∘ B) .output u z t ω -
        ∫ ω', scoreFromZero N (marks ∘ B) .output u z t ω' ∂P| ∂P ≤
      12 * gainBound α U * Real.sqrt (1 + t) := by
  have hc := scoreConcentration α hα U hU S P N B h u hu z t
  dsimp only at hc
  have hG1 : 1 ≤ gainBound α U := gainBound_ge α hU
  set G := gainBound α U
  set X := scoreFromZero N (marks ∘ B) .output u z t
  set m := ∫ ω, X ω ∂P
  set r := Real.sqrt (1 + (t : ℝ))
  have hr1 : 1 ≤ r := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ r := Real.sqrt_le_sqrt (by linarith [NNReal.coe_nonneg t])
  have hpos : 0 < 2 * G * r := by positivity
  set θ := 1 / (2 * G * r)
  have hθ0 : 0 < θ := one_div_pos.2 hpos
  have hθ : |θ| ≤ 1 / (2 * G) := by
    rw [abs_of_pos hθ0]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  obtain ⟨-, -, hip, hep⟩ := hc.1 θ hθ
  obtain ⟨-, -, him, hem⟩ := hc.1 (-θ) (by rwa [abs_neg])
  have hpt : ∀ ω, θ * |X ω - m| ≤
      Real.exp (θ * (X ω - m)) + Real.exp (-θ * (X ω - m)) := by
    intro ω
    have h1 := Real.add_one_le_exp (θ * |X ω - m|)
    have h2 : Real.exp (θ * |X ω - m|) ≤
        Real.exp (θ * (X ω - m)) + Real.exp (-θ * (X ω - m)) := by
      rcases abs_cases (X ω - m) with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx]
      · linarith [Real.exp_pos (-θ * (X ω - m))]
      · rw [show θ * -(X ω - m) = -θ * (X ω - m) by ring]
        linarith [Real.exp_pos (θ * (X ω - m))]
    linarith
  have hXi : Integrable X P := Competition.score_int h t z u
  have hYi : Integrable (fun ω => |X ω - m|) P := (hXi.sub (integrable_const m)).abs
  have hint : ∫ ω, θ * |X ω - m| ∂P ≤
      ∫ ω, (Real.exp (θ * (X ω - m)) + Real.exp (-θ * (X ω - m))) ∂P :=
    integral_mono (hYi.const_mul θ) (hip.add him) hpt
  rw [integral_const_mul, integral_add hip him] at hint
  have e : θ * (2 * G * r) = 1 := one_div_mul_cancel hpos.ne'
  have hq : G ^ 2 * θ ^ 2 * (t : ℝ) ≤ 1 / 4 := by
    have hsq : r ^ 2 = 1 + t := Real.sq_sqrt (by linarith [NNReal.coe_nonneg t])
    have e2 : 4 * (G ^ 2 * θ ^ 2) * r ^ 2 = 1 := by
      calc 4 * (G ^ 2 * θ ^ 2) * r ^ 2 = (θ * (2 * G * r)) ^ 2 := by ring
        _ = 1 := by rw [e]; norm_num
    rw [hsq] at e2
    nlinarith [sq_nonneg (G * θ)]
  have he : Real.exp (G ^ 2 * θ ^ 2 * (t : ℝ)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 (hq.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)))
      (le_trans Real.exp_one_lt_d9.le (by norm_num))
  rw [neg_sq] at hem
  have h6 : θ * ∫ ω, |X ω - m| ∂P ≤ 6 := by linarith
  have hI0 : 0 ≤ ∫ ω, |X ω - m| ∂P := integral_nonneg fun _ => abs_nonneg _
  calc ∫ ω, |X ω - m| ∂P = (θ * ∫ ω, |X ω - m| ∂P) * (2 * G * r) := by
        rw [mul_comm θ, mul_assoc, e, mul_one]
    _ ≤ 6 * (2 * G * r) := mul_le_mul_of_nonneg_right h6 hpos.le
    _ = 12 * G * r := by ring

/-- E|Z_t^0(0)| ≤ K biasScale(t) for every duration t ≥ 0, including t < 1. -/
lemma affine_abs_le (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (u : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : Time,
      ∫ ω, |affineScore P N B u 0 0 0 t ω| ∂P ≤ K * biasScale t := by
  obtain ⟨C, hC, hd⟩ := scoreDeficit α hα |u| (abs_nonneg u)
  have hG1 : 1 ≤ gainBound α |u| := gainBound_ge α (abs_nonneg u)
  refine ⟨24 * gainBound α |u| + C, by linarith, fun t => ?_⟩
  have hdt := hd S P N B h u le_rfl 0 t
  dsimp only at hdt
  obtain ⟨-, hd0, hd1⟩ := hdt
  have hc := centred_abs_le h hα (abs_nonneg u) le_rfl 0 t
  set X := scoreFromZero N (marks ∘ B) .output u 0 t
  set m := ∫ ω, X ω ∂P
  set v := velocity P N (marks ∘ B) u
  have hXi : Integrable X P := Competition.score_int h t 0 u
  have hpt : ∀ ω, |affineScore P N B u 0 0 0 t ω| ≤ |X ω - m| + ((t : ℝ) * v - m) := by
    intro ω
    have e : affineScore P N B u 0 0 0 t ω = X ω - (t : ℝ) * v := by
      simp [affineScore, X, v]
    rw [e]
    calc |X ω - (t : ℝ) * v| ≤ |X ω - m| + |m - (t : ℝ) * v| := abs_sub_le _ _ _
      _ = |X ω - m| + ((t : ℝ) * v - m) := by rw [abs_sub_comm m, abs_of_nonneg hd0]
  have hA : Integrable (fun ω => |X ω - m|) P := (hXi.sub (integrable_const m)).abs
  have hZi : Integrable (fun ω => |X ω - m| + ((t : ℝ) * v - m)) P :=
    hA.add (integrable_const _)
  have hb := sqrt_le_biasScale t
  calc ∫ ω, |affineScore P N B u 0 0 0 t ω| ∂P
      ≤ ∫ ω, (|X ω - m| + ((t : ℝ) * v - m)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hZi (ae_of_all _ hpt)
    _ = ∫ ω, |X ω - m| ∂P + ((t : ℝ) * v - m) := by
        rw [integral_add hA (integrable_const _)]
        simp
    _ ≤ 12 * gainBound α |u| * Real.sqrt (1 + t) + C * biasScale t := add_le_add hc hd1
    _ ≤ (24 * gainBound α |u| + C) * biasScale t := by
        have := mul_le_mul_of_nonneg_left hb (show 0 ≤ 12 * gainBound α |u| by linarith)
        nlinarith

omit [IsProbabilityMeasure P] in
lemma affineMean_nonneg (u j : ℝ) : 0 ≤ affineMean P N B u j :=
  integral_nonneg fun _ => abs_nonneg _

/-- The records of m are bounded on [0, s]. -/
lemma affine_record_bdd (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (u s : ℝ) :
    BddAbove (affineMean P N B u '' Icc 0 s) := by
  obtain ⟨K, hK0, hK⟩ := affine_abs_le h hα u
  refine ⟨K * biasScale s.toNNReal, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact (hK _).trans (mul_le_mul_of_nonneg_left
    (biasScale_mono (Real.toNNReal_le_toNNReal hj.2)) hK0)

/-- The set defining D(T) is bounded above for T ≥ 1. -/
lemma affine_horizon_bdd (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (u : ℝ) {T : ℝ}
    (hT : 1 ≤ T) :
    BddAbove ((fun s => (T / s) ^ ((3 : ℝ) / 4) * recordSize (affineMean P N B u) s) ''
      Ici T) := by
  obtain ⟨K, hK0, hK⟩ := affine_abs_le h hα u
  refine ⟨1 + 3 * K * T ^ ((3 : ℝ) / 4), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs1 : 1 ≤ s := le_trans hT hs
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have ha : recordSize (affineMean P N B u) s ≤ 1 + 3 * K * s ^ ((3 : ℝ) / 4) := by
    refine recordSize_le hs0.le fun j hj => ?_
    have h1 : affineMean P N B u j ≤ K * biasScale s.toNNReal :=
      (hK _).trans (mul_le_mul_of_nonneg_left
        (biasScale_mono (Real.toNNReal_le_toNNReal hj.2)) hK0)
    have h2 : biasScale s.toNNReal ≤ 3 * s ^ ((3 : ℝ) / 4) := by
      have := biasScale_le_rpow (t := s.toNNReal) (by rw [Real.coe_toNNReal _ hs0.le]; exact hs1)
      rwa [Real.coe_toNNReal _ hs0.le] at this
    have := mul_le_mul_of_nonneg_left h2 hK0
    linarith
  have hq0 : 0 ≤ (T / s) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (div_nonneg hT0.le hs0.le) _
  have hq1 : (T / s) ^ ((3 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hT0.le hs0.le) ((div_le_one hs0).2 hs) (by norm_num)
  calc (T / s) ^ ((3 : ℝ) / 4) * recordSize (affineMean P N B u) s
      ≤ (T / s) ^ ((3 : ℝ) / 4) * (1 + 3 * K * s ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left ha hq0
    _ = (T / s) ^ ((3 : ℝ) / 4) + 3 * K * ((T / s) ^ ((3 : ℝ) / 4) * s ^ ((3 : ℝ) / 4)) := by
        ring
    _ = (T / s) ^ ((3 : ℝ) / 4) + 3 * K * T ^ ((3 : ℝ) / 4) := by
        rw [div_rpow_mul_rpow hT0.le hs0]
    _ ≤ 1 + 3 * K * T ^ ((3 : ℝ) / 4) := by linarith

/-- 1 ≤ D(T), and E|Z_s^0(0)| + 1 ≤ D(T) for every duration s ≤ T (T ≥ 1). -/
theorem affine_size (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (u : ℝ) {T : ℝ}
    (hT : 1 ≤ T) :
    1 ≤ horizonScale (affineMean P N B u) T ∧
    ∀ s : Time, (s : ℝ) ≤ T →
      affineMean P N B u s + 1 ≤ horizonScale (affineMean P N B u) T := by
  have hT0 : 0 < T := by linarith
  have hrec : recordSize (affineMean P N B u) T ≤ horizonScale (affineMean P N B u) T := by
    have := le_csSup (affine_horizon_bdd h hα u hT)
      (mem_image_of_mem _ (show T ∈ Ici T from le_refl T))
    simpa only [horizonScale, div_self hT0.ne', Real.one_rpow, one_mul] using this
  have hj : ∀ j ∈ Icc 0 T, affineMean P N B u j + 1 ≤ recordSize (affineMean P N B u) T := by
    intro j hj
    unfold recordSize
    linarith [le_csSup (affine_record_bdd h hα u T) (mem_image_of_mem _ hj)]
  refine ⟨?_, fun s hs => (hj s ⟨s.2, hs⟩).trans hrec⟩
  linarith [hj T ⟨hT0.le, le_rfl⟩, affineMean_nonneg (P := P) (N := N) (B := B) u T]

end TetrominoDeposition.Speed
