/-
Le Chen. The lower half of L:mix-profile, from the gain for sets of
prices. The whole set of prices gives the growth of the second moment; the fourth moment turns
the second moment into a first moment, which passes to the flat limits. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ProfileUpper
public import TetrominoDeposition.Mix.LowerFirst
public import TetrominoDeposition.Mix.SpaceMomentsClosure
public import TetrominoDeposition.Mix.PowerClosure
public import TetrominoDeposition.Mix.UpperJoin
public import TetrominoDeposition.Mix.PaySumClosure
public import TetrominoDeposition.Cell.ExpectedPowers
public import TetrominoDeposition.Cell.StationaryMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Graphical (Profile shift)
open Ages (Diagram)
open Cell.Competition

universe v

section OneDiagram

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The gain at one price in physical units. -/
lemma call_tie (T : ℝ) (m : ℕ) (a : ℤ) : callGain X T m a =
    X.d * tieCost X.law X.N X.B (X.physical T) m a := by
  have h (k : ℕ) : priceCall X T k (X.d * a) =
      X.d * hinge X.law X.N X.B (X.physical T) k 0 a := by
    unfold priceCall hinge
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [Lower.gap_score, ← mul_sub, mul_max_of_nonneg _ _ X.d_pos.le, mul_zero]
  unfold callGain tieCost
  rw [h, h, mul_sub]
  push_cast
  rfl

lemma square_flat (T : ℝ) (m : ℕ) : ∫ ω, priceGap X T m ω ^ 2 ∂X.law =
    X.d ^ 2 * flatMoment X.law X.N X.B (X.physical T) m 2 := by
  unfold flatMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  rw [Lower.gap_score, mul_pow]

/-- E:power-tie-sum in sticky units: summed over all prices with the mass √α, the gain is half of
the growth of the second moment. -/
lemma gain_all (T : ℝ) (m : ℕ) : X.d * ∑' a : ℤ, callGain X T m a =
    (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2 := by
  have h := (tie_sum X.clocks (X.physical T) (m:ℤ)).tsum_eq
  simp only [call_tie, tsum_mul_left]
  rw [h, square_flat, square_flat]
  push_cast
  ring

/-- Every gap is a price. -/
lemma gap_price (T : ℝ) (m : ℕ) : ∀ᵐ ω ∂X.law, ω ∈ gapIn X T m univ := by
  filter_upwards [integer_diff X.clocks (X.physical T) m] with ω ⟨a, ha⟩
  exact ⟨a, mem_univ _, by rw [Lower.gap_score, ha]⟩

end OneDiagram

/-- Statement 3: the growth of the second moment. -/
theorem energy_gain (hG : UniformSetGain.{v}) : UniformEnergyGain.{v} := by
  obtain ⟨ξ, hξ, gain⟩ := hG (1/8) (by norm_num)
  obtain ⟨c, hc, meet⟩ := Lower.meet_half.{v}
  refine ⟨c, ξ, hc, hξ, fun S _ X T hT m hm hr => ?_⟩
  have hα : (X.α:ℝ) ≤ T := by linarith [X.α.2.2]
  have hi (k : ℕ) : Integrable (fun ω => priceGap X T k ω ^ 2) X.law := by
    simpa only [sq_abs] using gap_pow_int X hα k 2
  refine ⟨hi m, hi (m+1), ?_⟩
  have g := (gain S X T hα m hm).2.2 univ
  rw [tsum_univ, gain_all] at g
  have cover : ∀ᵐ ω ∂X.law, ω ∈ (univ : Set S) →
      ω ∈ (canMeet X T m ∩ gapIn X T m univ) ∪ {ω | ω ∉ canMeet X T m} := by
    filter_upwards [gap_price X T m] with ω h _
    by_cases h1 : ω ∈ canMeet X T m
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr h1
  have h := (Cell.real_event_le cover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  have h2 := meet S X T hT m hm hr
  nlinarith

/-- The range m (1 + D)² ≤ a T of `UniformEnergyGain` holds at each fixed distance from an age that
does not depend on the fraction. It uses E:power-saving (unit F4), which has no open input. -/
theorem gain_range (a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ T₀ : ℝ, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), T₀ ≤ T →
      (m:ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T := by
  obtain ⟨U, γ, C, hU, hγ, hγ', hC, H⟩ := saving_from_pay.{v} paySum
  let K := (m:ℝ) * (1 + 2*C)^2 / a
  have hK : 0 ≤ K := by positivity
  refine ⟨max 1 (K ^ (1/(2*γ))), fun S _ X T hT => ?_⟩
  have h1 : 1 ≤ T := (le_max_left _ _).trans hT
  have h0 : 0 < T := by linarith
  obtain ⟨hm, hb⟩ := H S X T h1 0 (by simpa using hU.le) 0
  let F := fun ω => X.score 0 T 0 0 ω - T * X.speed 0
  have hF : MemLp F 1 X.law := hm.mono_exponent (by norm_num)
  have hi : Integrable F X.law := memLp_one_iff_integrable.1 hF
  have hn : ∫ ω, |F ω| ∂X.law ≤ C * T ^ (1/2 - γ : ℝ) := by
    refine le_trans (le_of_eq ?_) ((ENNReal.toReal_mono hm.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 4) (by norm_num))).trans hb)
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hi.1]
    · rfl
    · exact hi.aestronglyMeasurable
  have hmean : X.mean T 0 = ∫ ω, F ω ∂X.law + T * X.speed 0 := by
    have hs : Integrable (X.score 0 T 0 0) X.law := by
      refine (hi.add (integrable_const (T * X.speed 0))).congr
        (Filter.Eventually.of_forall fun ω => ?_)
      simp [F]
    simp only [F, Diagram.mean]
    rw [integral_sub hs (integrable_const _)]
    simp
  have hf : X.fluct T 0 ≤ 2 * (C * T ^ (1/2 - γ : ℝ)) := by
    have hle : X.fluct T 0 ≤ ∫ ω, (|F ω| + |∫ ω, F ω ∂X.law|) ∂X.law := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hi.abs.add (integrable_const _)) (Filter.Eventually.of_forall fun ω => ?_)
      have e : X.score 0 T 0 0 ω - X.mean T 0 = F ω - ∫ ω, F ω ∂X.law := by
        rw [hmean]; simp only [F]; ring
      simpa only [e] using abs_sub (F ω) (∫ ω, F ω ∂X.law)
    rw [integral_add hi.abs (integrable_const _)] at hle
    have := abs_integral_le_integral_abs (f := F) (μ := X.law)
    simp only [integral_const, probReal_univ, one_smul] at hle
    linarith
  have hp : 1 ≤ T ^ (1/2 - γ : ℝ) := Real.one_le_rpow h1 (by linarith)
  have hf0 : 0 ≤ X.fluct T 0 := integral_nonneg fun _ => abs_nonneg _
  have hsq : (1 + X.fluct T 0)^2 ≤ (1 + 2*C)^2 * T ^ (1 - 2*γ : ℝ) := by
    have e : T ^ (1 - 2*γ : ℝ) = (T ^ (1/2 - γ : ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; push_cast; ring
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
  have hbig : K ≤ T ^ (2*γ : ℝ) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK _) ((le_max_right _ _).trans hT)
      (by linarith : 0 ≤ 2*γ)
    rwa [← Real.rpow_mul hK, one_div_mul_cancel (by linarith), Real.rpow_one] at this
  have hsplit : T ^ (2*γ : ℝ) * T ^ (1 - 2*γ : ℝ) = T := by
    rw [← Real.rpow_add h0]; ring_nf; exact Real.rpow_one T
  calc (m:ℝ) * (1 + X.fluct T 0)^2 ≤ m * ((1 + 2*C)^2 * T ^ (1 - 2*γ : ℝ)) := by gcongr
    _ = a * (K * T ^ (1 - 2*γ : ℝ)) := by simp only [K]; field_simp
    _ ≤ a * (T ^ (2*γ : ℝ) * T ^ (1 - 2*γ : ℝ)) := by gcongr
    _ = a * T := by rw [hsplit]

/-- At each fixed distance, from an age that does not depend on the fraction, E X_n² ≥ ξ (n-1). -/
theorem late_square (hE : UniformEnergyGain.{v}) : ∃ ξ : ℝ, 0 < ξ ∧ ∀ n : ℕ, ∃ T₀ : ℝ,
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), T₀ ≤ T →
      ξ * n ≤ ∫ ω, priceGap X T (n+1) ω ^ 2 ∂X.law := by
  obtain ⟨a, ξ, ha, hξ, H⟩ := hE
  refine ⟨ξ, hξ, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨0, fun S _ X T _ => ?_⟩
    rw [Nat.cast_zero, mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  | succ n ih =>
    obtain ⟨T₀, h0⟩ := ih
    obtain ⟨T₁, h1⟩ := gain_range.{v} a ha (n+1)
    refine ⟨max 2 (max T₀ T₁), fun S _ X T hT => ?_⟩
    have a1 := h0 S X T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
    have a2 := (H S X T ((le_max_left _ _).trans hT) (n+1) (by omega)
      (h1 S X T (((le_max_right _ _).trans (le_max_right _ _)).trans hT))).2.2
    push_cast
    linarith

/-- The first moment, capped at l √n, at late ages. The constants do not depend on the fraction. -/
theorem late_first (hE : UniformEnergyGain.{v}) (hs : UniformSpatialMoments.{v}) :
    ∃ l h : ℝ, 0 < l ∧ 0 < h ∧ ∀ n : ℕ, 2 ≤ n → ∃ T₀ : ℝ,
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), T₀ ≤ T →
        h * Real.sqrt n ≤ ∫ ω, min |priceGap X T n ω| (l * Real.sqrt n) ∂X.law := by
  obtain ⟨ξ, hξ, H⟩ := late_square hE
  obtain ⟨L, hL⟩ := hs
  let M := max 1 (L 4)
  have hM : 0 < M := lt_max_of_lt_left one_pos
  let l := Real.sqrt (4 * M / ξ)
  have hl : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 4 * M / ξ := Real.sq_sqrt (by positivity)
  refine ⟨l, ξ / (4 * l), hl, by positivity, fun n hn => ?_⟩
  obtain ⟨T₀, h0⟩ := H (n-1)
  refine ⟨max 1 T₀, fun S _ X T hT => ?_⟩
  have hα : (X.α:ℝ) ≤ T := X.α.2.2.trans ((le_max_left _ _).trans hT)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have a1 := h0 S X T ((le_max_right _ _).trans hT)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at a1
  have hi : Integrable (fun ω => priceGap X T n ω ^ 4) X.law := by
    simpa only [Even.pow_abs (by decide : Even 4)] using gap_pow_int X hα n 4
  have a2 : ∫ ω, priceGap X T n ω ^ 4 ∂X.law ≤ M * (n:ℝ) ^ 2 := by
    have h := (hL S X T hα 4 0 n (by norm_num) (by omega)).2
    simp only [Even.pow_abs (by decide : Even 4), zero_add] at h
    rw [show ((4:ℕ):ℝ)/2 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have a3 := Cell.StationaryMoments.clipped (a := l * Real.sqrt n) (by positivity)
    (gap_meas X hα n) hi
  set I := ∫ ω, min |priceGap X T n ω| (l * Real.sqrt n) ∂X.law
  have a4 : (∫ ω, priceGap X T n ω ^ 4 ∂X.law) / (l * Real.sqrt n) ^ 2 ≤ ξ / 4 * n := by
    rw [mul_pow, hl2, hq2, div_le_iff₀ (by positivity)]
    refine a2.trans (le_of_eq ?_)
    field_simp
  have a5 : ξ / 4 * n ≤ l * Real.sqrt n * I := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have e : ξ / 4 * n = ξ / 4 * Real.sqrt n * Real.sqrt n := by rw [mul_assoc, ← sq, hq2]
  rw [e] at a5
  have a6 := le_of_mul_le_mul_right (show ξ / 4 * Real.sqrt n * Real.sqrt n ≤
    l * I * Real.sqrt n by linarith) hq
  linarith

/-- A lower bound of a capped first moment at late ages passes to a flat limit. -/
theorem limit_first {S : Type v} [MeasurableSpace S] (X : Diagram S) (ν : Measure (Profile ℝ))
    (hν : X.FlatLimit ν) (n : ℕ) {b c T₀ : ℝ} (hb : 0 ≤ b)
    (h : ∀ T : ℝ, T₀ ≤ T → c ≤ ∫ ω, min |priceGap X T n ω| b ∂X.law) :
    c ≤ ∫ P, min |P 0 - P n| b ∂ν := by
  let F := fun P : Profile ℝ => -min |P 0 - P n| b
  have hF : Continuous F :=
    (((continuous_apply 0).sub (continuous_apply (n:ℤ))).abs.min continuous_const).neg
  have bd (P : Profile ℝ) : |F P| ≤ b := by
    rw [abs_neg, abs_of_nonneg (le_min (abs_nonneg _) hb)]
    exact min_le_right _ _
  obtain ⟨T, h0, hT, hl⟩ := hν.2.2
  obtain ⟨hi, ht⟩ := hl F hF ⟨b, bd⟩ ⟨{0, (n:ℤ)}, fun P Q e => by
    simp only [F]; rw [e (by simp), e (by simp)]⟩
  have e (t : ℝ) : ∫ ω, F (Ages.repin fun i => X.score 0 t 0 i ω) ∂X.law =
      -∫ ω, min |priceGap X t n ω| b ∂X.law := by
    simp only [F, integral_neg, Ages.repin, sub_sub_sub_cancel_right, priceGap]
  have key := Cell.StationaryMoments.average_le h0 hT hi ht (M := 0) (c := -c) (fun t => ?_) ?_
  · simp only [F, integral_neg] at key
    linarith
  · rw [e]
    exact neg_nonpos.2 (integral_nonneg fun _ => le_min (abs_nonneg _) hb)
  · filter_upwards [eventually_ge_atTop T₀] with t h1
    rw [e]
    exact neg_le_neg (h t h1)

/-- Statement 4: E:mix-9, lower bound, the first bond included. -/
theorem profile_lower (hE : UniformEnergyGain.{v}) (hs : UniformSpatialMoments.{v}) :
    UniformProfileLower.{v} := by
  obtain ⟨l, h, hl, hh, H⟩ := late_first hE hs
  refine ⟨h / 2, by positivity, fun S _ X ν hν m hm => ?_⟩
  have hv := (Cell.stationaryInputs.{v} S X).2 ν hν
  have hi (i : ℤ) : Integrable (fun P : Profile ℝ => P i) ν := (hv.1 i).1
  refine ⟨(hi m).abs, ?_⟩
  have large (n : ℕ) (hn : 2 ≤ n) : h * Real.sqrt n ≤ ∫ P, |P n| ∂ν := by
    obtain ⟨T₀, h0⟩ := H n hn
    refine (limit_first X ν hν n (by positivity) (h0 S X)).trans ?_
    refine integral_mono_of_nonneg (.of_forall fun P => le_min (abs_nonneg _) (by positivity))
      (hi n).abs ?_
    filter_upwards [hν.2.1] with P hP
    rw [hP, zero_sub, abs_neg]
    exact min_le_left _ _
  by_cases h2 : 2 ≤ m
  · exact (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans (large m h2)
  obtain rfl : m = 1 := by omega
  have a1 := (large 2 le_rfl).trans
    (Cell.StationaryMoments.distance_two (fun i => (hv.1 i).2.2) hi)
  have a2 : (1:ℝ) ≤ Real.sqrt (2:ℕ) := by simp
  have a3 := mul_le_mul_of_nonneg_left a2 hh.le
  rw [Nat.cast_one, Real.sqrt_one]
  push_cast at a1 a3 ⊢
  linarith

/-- **The lower half of L:mix-profile.** -/
theorem profileLowerSupply : ProfileLowerSupply.{v} := fun hG hs =>
  ⟨energy_gain hG, profile_lower (energy_gain hG) hs⟩

end TetrominoDeposition.Mix
