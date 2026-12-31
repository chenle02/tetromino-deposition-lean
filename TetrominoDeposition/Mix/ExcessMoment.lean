/-
Le Chen. Proof: the second moment of the tilted maximum, with a bound
that does not depend on the slope, on the number of pieces or on the fraction. E:mix-n-39-5.
Book, Chapter 19. L:mix-n-41 is not used.
-/
module

public import TetrominoDeposition.Mix.PathBins
public import TetrominoDeposition.Mix.DisplacementTarget
public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.FixedVarianceMoment
import TetrominoDeposition.Cell.PhysicalExcess.MomentMarkov
import TetrominoDeposition.Ages.SpeedInputSpread
import TetrominoDeposition.Ages.SlabCut
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Excess

open Graphical Cell
open Ages (Diagram)
open PathBins (PieceBound growth path_bins)

section Units

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {t u b : ℝ}

/-- The tilted maximum over the paths of length t from the site y, at the slope u and the scale b.
With p = u b this is the maximum of X + V/p. -/
def tilt (u b t : ℝ) (y : ℤ) (ω : S) : ℝ := (X.score 0 t u y ω - t * X.speed 0) / (u * b ^ 2)

/-- The physical speed at the slope zero. -/
def flatSpeed : ℝ := velocity X.law X.N (marks ∘ X.B) 0

lemma physical_coe (ht : 0 ≤ t) : (X.physical t : ℝ) = t / X.α :=
  Real.coe_toNNReal _ (div_nonneg ht X.pos.le)

lemma alpha_eq : (X.α : ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm

lemma centred_eq (ht : 0 ≤ t) (u : ℝ) (y : ℤ) (ω : S) : X.score 0 t u y ω - t * X.speed 0 =
    X.d * (scoreFromZero X.N (marks ∘ X.B) .output (u / X.d) y (X.physical t) ω -
      (X.physical t : ℝ) * flatSpeed X) := by
  have hd := X.d_pos.ne'
  rw [Ages.SpeedInputProof.score_eq, physical_coe X ht, alpha_eq, Diagram.speed, zero_div, flatSpeed]
  field_simp
  ring

/-- The physical variable of the fixed-fraction chapter, at the slope u/d, is the same. -/
lemma tilt_eq (ht : 0 ≤ t) (u b : ℝ) (y : ℤ) : tilt X u b t y =
    PhysicalExcess.tilted X.N X.B (flatSpeed X) (u / X.d) b (X.physical t) y := by
  have hd := X.d_pos.ne'
  funext ω
  rw [tilt, PhysicalExcess.tilted, centred_eq X ht]
  field_simp

lemma tilt_int (ht : 0 ≤ t) (u b : ℝ) (y : ℤ) : Integrable (tilt X u b t y) X.law := by
  have := X.prob
  rw [tilt_eq X ht]
  exact PhysicalExcess.tilted_int X.clocks _ _ _ _ _

variable {X}

/-- A path with the score of a pair of sites. -/
lemma score_path {ω : S} (hn : good (X.N ω)) {e q : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) {x y : ℤ}
    (h : X.HasScore e t u x y ω q) : ∃ (cs : List ℤ) (k : ℤ), pathOn X e t ω cs x y k ∧
      q = X.d * k - X.drift * t + u * ((x:ℝ) - y) := by
  obtain ⟨k, hk, hq⟩ := h
  obtain ⟨k', hk', cs, hcs⟩ := optimal_weight hn (X.slab e t).property
    (hk ▸ WithBot.coe_ne_bot)
  obtain rfl : k = k' := WithBot.coe_inj.1 (hk.symm.trans hk')
  rw [X.slab_start, X.slab_finish he ht] at hcs
  exact ⟨cs, k, hcs, hq⟩

end Units

section Tails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The bound for the second moment, from the constants of the two tails. -/
def squareBound (K C F c : ℝ) : ℝ :=
  Real.sqrt (2 * FixedVariance.weight (C+F) (min 1 c) * K ^ 2)

lemma squareBound_pos {K C F c : ℝ} (hK : 0 < K) : 0 < squareBound K C F c := by
  have := zero_lt_one.trans_le (FixedVariance.weight_one (C+F) (min 1 c))
  exact Real.sqrt_pos.2 (by positivity)

/-- Two exponential tails give a second moment, with a constant before the space. -/
lemma tails_square {K C F c : ℝ} (hK : 0 < K) (hC : 0 < C) (hF : 0 < F) (hc : 0 < c)
    {Y : Ω → ℝ} (hi : Integrable Y P)
    (hu : ∀ z : ℝ, 1 ≤ z → P.real {ω | z * K < Y ω} ≤ C * Real.exp (-z))
    (hl : ∀ z : ℝ, 1 ≤ z → P.real {ω | Y ω < -(z * K)} ≤ F * Real.exp (-(c * z))) :
    MemLp Y 2 P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ squareBound K C F c ^ 2 := by
  have hd : 0 < min 1 c := lt_min zero_lt_one hc
  have hw := zero_lt_one.trans_le (FixedVariance.weight_one (C+F) (min 1 c))
  have tails (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z * K < |Y ω|} ≤ (C+F) * Real.exp (-(min 1 c * z)) := by
    have hn := zero_le_one.trans hz
    have h₁ : min 1 c * z ≤ z :=
      (mul_le_mul_of_nonneg_right (min_le_left 1 c) hn).trans_eq (one_mul _)
    have h₂ : min 1 c * z ≤ c * z := mul_le_mul_of_nonneg_right (min_le_right 1 c) hn
    have h₃ : {ω | z * K < |Y ω|} ⊆ {ω | z * K < Y ω} ∪ {ω | Y ω < -(z * K)} := by
      intro ω hω
      rcases lt_abs.1 (show z * K < |Y ω| from hω) with h | h
      · exact .inl h
      · exact .inr (show Y ω < -(z * K) by linarith)
    calc _ ≤ C * Real.exp (-z) + F * Real.exp (-(c * z)) :=
          (measureReal_mono h₃).trans ((measureReal_union_le _ _).trans
            (add_le_add (hu z hz) (hl z hz)))
      _ ≤ C * Real.exp (-(min 1 c * z)) + F * Real.exp (-(min 1 c * z)) := by gcongr
      _ = _ := by ring
  obtain ⟨h₂, he⟩ := FixedVariance.second hi.aemeasurable (add_pos hC hF) hd hK tails
  rw [squareBound, Real.sq_sqrt (by positivity)]
  exact ⟨(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 h₂, he⟩

end Tails

/-- The threshold of the two tails. κ is the lower bound per piece for the exponent. -/
def level (c F σ κ : ℝ) : ℝ := 2 + (2 + growth c F σ) / (σ/2 * κ)

lemma growth_pos {c F σ : ℝ} (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ) : 0 < growth c F σ :=
  mul_pos (PhysicalModulus.expMomentBound_pos hF (half_pos hσ) (half_lt_self hσ))
    (PhysicalModulus.rowGapB_pos (by positivity))

lemma level_ge {c F σ κ : ℝ} (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ) (hκ : 0 < κ) :
    2 ≤ level c F σ κ :=
  le_add_of_nonneg_right (div_nonneg (by linarith [growth_pos hc hF hσ]) (by positivity))

lemma level_use {c F σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) :
    2 + growth c F σ ≤ σ/2 * κ * level c F σ κ := by
  have h : 0 < σ/2 * κ := by positivity
  rw [level, mul_add, mul_div_cancel₀ _ h.ne']
  linarith

section Moment

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {t u b r a c F σ κ : ℝ} {m : ℕ}

/-- The bound of the bins at one winner of the tilted maximum. -/
lemma tilt_upper (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ)
    (h : PieceBound X r a c F σ) (hm : 1 ≤ m) (hu : 0 < u) (hb : 0 < b) (hua : u * a ≤ c/2)
    (hκ : 0 < κ) (hκm : κ * m ≤ u * b ^ 2 / a) {z : ℝ} (hz : 1 ≤ z) :
    X.law.real {ω | z * level c F σ κ < tilt X u b (m * r) 0 ω} ≤ 1 * Real.exp (-z) := by
  have := X.prob
  obtain ⟨W, hW, hmean, hp⟩ := path_bins X hr ha hc hF hσ h m
  have hg := growth_pos hc hF hσ
  have hK := level_ge hc hF hσ hκ
  have ht : 0 ≤ (m:ℝ) * r := mul_nonneg (Nat.cast_nonneg m) hr
  let R := σ/2 * κ * m * (z * level c F σ κ)
  let E := {ω | z * level c F σ κ < tilt X u b (m * r) 0 ω}
  have hE : X.law E ≤ X.law {ω | ENNReal.ofReal (Real.exp R) ≤ W ω} := by
    refine measure_mono_ae ?_
    filter_upwards [search_event X.clocks.1, hp] with ω hω hpω hlt
    obtain ⟨x, hx⟩ := Diagram.score_winner (X := X) hω.1 hω.2 0 (m * r) u 0
    obtain ⟨cs, k, hcs, hk⟩ := score_path hω.1 le_rfl ht hx
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hpω cs x k hcs)
    have hT : u * b ^ 2 / a * tilt X u b (m * r) 0 ω =
        pathValue X (m * r) a k + u / a * x := by
      rw [tilt, hk, pathValue, Int.cast_zero, sub_zero]
      field_simp
      ring
    have hx' : u / a * x ≤ c/2 * (|(x:ℝ)| / a ^ 2) := by
      calc u / a * x ≤ u / a * |(x:ℝ)| := by gcongr; exact le_abs_self _
        _ = u * a * (|(x:ℝ)| / a ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have hlt' : z * level c F σ κ < tilt X u b (m * r) 0 ω := hlt
    have hz0 : 0 < z * level c F σ κ := by positivity
    calc R = σ/2 * (κ * m * (z * level c F σ κ)) := by unfold R; ring
      _ ≤ σ/2 * (u * b ^ 2 / a * tilt X u b (m * r) 0 ω) := by gcongr
      _ ≤ _ := by rw [hT]; gcongr
  have h₁ : ENNReal.ofReal (Real.exp R) * X.law E ≤ ENNReal.ofReal (growth c F σ ^ m) := by
    rw [ENNReal.ofReal_pow hg.le]
    exact (mul_le_mul_right hE _).trans
      ((mul_meas_ge_le_lintegral hW _).trans hmean)
  have h₂ : Real.exp R * X.law.real E ≤ growth c F σ ^ m := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (by positivity)] at this
  have h₃ : growth c F σ ^ m ≤ 1 * m * growth c F σ ^ m := by
    rw [one_mul]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)
  exact le_of_mul_le_mul_left (h₂.trans (h₃.trans
    (PhysicalExcess.bin_prefactor one_pos hg hm hz (level_use hσ hκ)))) (Real.exp_pos R)

/-- A flat winner bounds the tilted maximum from below. -/
lemma tilt_lower {f G K z : ℝ} (hu : 0 < u) (hb : 0 < b) (hp : 1 ≤ u * b)
    (hK : 2 ≤ K) (hz : 1 ≤ z)
    (hf : X.law.real {ω | z * b < |X.score 0 t 0 0 ω - t * X.speed 0|} ≤ G * Real.exp (-(f * z)) ∧
      X.law.real (startsFar X t (z * b ^ 2)) ≤ G * Real.exp (-(f * z))) :
    X.law.real {ω | tilt X u b t 0 ω < -(z * K)} ≤ 2 * G * Real.exp (-(f * z)) := by
  have := X.prob
  have hE : X.law {ω | tilt X u b t 0 ω < -(z * K)} ≤
      X.law ({ω | z * b < |X.score 0 t 0 0 ω - t * X.speed 0|} ∪ startsFar X t (z * b ^ 2)) := by
    refine measure_mono_ae ?_
    filter_upwards [search_event X.clocks.1] with ω hω hlt
    by_contra hno
    rw [mem_union, not_or] at hno
    have h₁ : |X.score 0 t 0 0 ω - t * X.speed 0| ≤ z * b := not_lt.1 hno.1
    obtain ⟨x, hx⟩ := Diagram.score_winner (X := X) hω.1 hω.2 0 t 0 0
    have h₂ : |(x:ℝ)| ≤ z * b ^ 2 := not_lt.1 fun h => hno.2 ⟨x, h, hx⟩
    have h₃ := (hx.tilt u).le_score hω.1 hω.2
    rw [sub_zero, Int.cast_zero, sub_zero] at h₃
    have h₄ : -(z * K) ≤ tilt X u b t 0 ω := by
      rw [tilt, le_div_iff₀ (by positivity)]
      have h₅ := mul_le_mul_of_nonneg_left (abs_le.1 h₂).1 hu.le
      have h₆ : z * b ≤ z * (u * b ^ 2) := by
        have := mul_le_mul_of_nonneg_right hp (show 0 ≤ z * b by positivity)
        linarith
      have h₇ : 2 * (z * (u * b ^ 2)) ≤ K * (z * (u * b ^ 2)) := by gcongr
      linarith [(abs_le.1 h₁).1]
    exact absurd hlt (not_lt.2 h₄)
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hE
  calc _ ≤ _ := hr
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ G * Real.exp (-(f * z)) + G * Real.exp (-(f * z)) := add_le_add hf.1 hf.2
    _ = _ := by ring

/-- **E:mix-n-39-5.** -/
theorem tilt_moment (hr : 0 ≤ r) (ha : 0 < a) (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ)
    (h : PieceBound X r a c F σ) (hm : 1 ≤ m) (ht : t = m * r) (hu : 0 < u) (hb : 0 < b)
    (hp : 1 ≤ u * b) (hua : u * a ≤ c/2) (hκ : 0 < κ) (hκm : κ * m ≤ u * b ^ 2 / a)
    {f G : ℝ} (hf : 0 < f) (hG : 0 < G)
    (hflat : ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * b < |X.score 0 t 0 0 ω - t * X.speed 0|} ≤ G * Real.exp (-(f * z)) ∧
      X.law.real (startsFar X t (z * b ^ 2)) ≤ G * Real.exp (-(f * z))) :
    MemLp (tilt X u b t 0) 2 X.law ∧
      ∫ ω, tilt X u b t 0 ω ^ 2 ∂X.law ≤ squareBound (level c F σ κ) 1 (2 * G) f ^ 2 := by
  have := X.prob
  have ht0 : 0 ≤ t := ht ▸ mul_nonneg (Nat.cast_nonneg m) hr
  have hK := level_ge hc hF hσ hκ
  refine tails_square (by linarith) one_pos (by positivity) hf (tilt_int X ht0 u b 0)
    (fun z hz => ?_) fun z hz => tilt_lower hu hb hp hK hz (hflat z (by linarith))
  rw [ht]
  exact tilt_upper hr ha hc hF hσ h hm hu hb hua hκ hκm hz

end Moment

end TetrominoDeposition.Mix.Excess
