/-
Le Chen. The flat input of the age estimates at every positive fraction. Book, Chapter 14
(L:power-log at slope zero, C:power-log). Statement.
-/
module

public import TetrominoDeposition.Ages.FlatInputTarget
public import TetrominoDeposition.Cell.CommonStationaryClosure
public import TetrominoDeposition.Cell.SpatialLogClosure
public import TetrominoDeposition.Speed.GainRate
public import TetrominoDeposition.Speed.ShortLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages

open Graphical Cell Cell.Competition

universe u

namespace FlatInputProof

/-- The sticky fluctuation at slope zero is √α times the physical mean
absolute deviation at time t/α. -/
lemma fluct_eq {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω) (t : ℝ) :
    X.fluct t 0 = X.d * scoreMAD X.law X.N X.B (X.physical t) 0 := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  let S : Ω → ℝ := scoreFromZero X.N (marks ∘ X.B) .output 0 0 (X.physical t)
  have e : ∀ ω, X.score 0 t 0 0 ω = X.d * S ω - X.drift * t := fun ω => by
    simp only [Diagram.score, Speed.slab_zero_eq, zero_div]
    rfl
  have hi : Integrable S X.law := by
    have h1 := X.score_integrable Speed.lineInput.{u} 0 t 0 0
    refine ((h1.add (integrable_const (X.drift * t))).const_mul X.d⁻¹).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, e]
    field_simp
    ring
  have hm : X.mean t 0 = X.d * (∫ ω, S ω ∂X.law) - X.drift * t := by
    simp only [Diagram.mean, e]
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have ha : ∀ ω, |X.score 0 t 0 0 ω - X.mean t 0| = X.d * |S ω - ∫ z, S z ∂X.law| := fun ω => by
    rw [e, hm, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
    congr 1
    ring
  simp only [Diagram.fluct, ha]
  rw [integral_const_mul]
  rfl

/-- The change of units in the logarithmic lower bound. -/
lemma growth_units {a c t L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) (ht : 1 ≤ t)
    (hL : 0 ≤ L) (h : c * (t / a) ≤ L ^ 4 * Real.log (2 + t / a) ^ 2) :
    (a ^ 2 * c / (1 + Real.log (1 / a)) ^ 2) ^ ((1:ℝ) / 4) * t ^ ((1:ℝ) / 4) /
      Real.log (2 + t) ^ 2 ≤ Real.sqrt a * L := by
  have hK0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  set K := 1 + Real.log (1 / a) with hK
  have hK1 : 1 ≤ K := by linarith
  have hl : 1 ≤ Real.log (2 + t) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set l := Real.log (2 + t) with hldef
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (2 + t / a) ≤ K * l := by
    have h1 : 2 + t / a ≤ (1 / a) * (2 + t) := by
      have : (1 / a) * (2 + t) = 2 / a + t / a := by ring
      rw [this]
      have : 2 ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity)] at h2
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 + t / a) :=
    Real.log_nonneg (by have : 0 < t / a := by positivity
                        linarith)
  have hl8 : l ^ 2 ≤ l ^ 8 := pow_le_pow_right₀ hl (by norm_num)
  have h3 : c * t ≤ L ^ 4 * (K ^ 2 * l ^ 8) := by
    calc c * t ≤ c * (t / a) := by
          gcongr; rw [le_div_iff₀ ha]; nlinarith
      _ ≤ L ^ 4 * Real.log (2 + t / a) ^ 2 := h
      _ ≤ L ^ 4 * (K * l) ^ 2 := by gcongr
      _ = L ^ 4 * (K ^ 2 * l ^ 2) := by ring
      _ ≤ L ^ 4 * (K ^ 2 * l ^ 8) := by gcongr
  have hq : ∀ x : ℝ, 0 ≤ x → (x ^ ((1:ℝ) / 4)) ^ 4 = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hsa : Real.sqrt a ^ 4 = a ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt ha.le]
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, mul_pow, mul_pow, hq _ (by positivity), hq _ ht0.le, hsa, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  calc a ^ 2 * c * t = a ^ 2 * (c * t) := by ring
    _ ≤ a ^ 2 * (L ^ 4 * (K ^ 2 * l ^ 8)) := by gcongr
    _ = a ^ 2 * L ^ 4 * (l ^ 2) ^ 4 * K ^ 2 := by ring

end FlatInputProof

open FlatInputProof in
/-- Invariant flat limits (A02) and the logarithmic growth of the fluctuation
at slope zero (L:power-log), at every fixed positive fraction. -/
theorem flatInputs : FlatInputs.{u} := by
  intro α hα
  obtain ⟨c, _, t₀, hc, -, ht₀, h⟩ := spatialLog.{u} α (Subtype.coe_lt_coe.mp (by simpa using hα))
  have hK : 0 ≤ Real.log (1 / (α : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith [α.2.2])
  refine ⟨((α:ℝ) ^ 2 * c / (1 + Real.log (1 / (α:ℝ))) ^ 2) ^ ((1:ℝ) / 4), t₀, by positivity,
    by linarith, fun Ω _ X hX => ⟨stationaryInputs.{u} Ω X, fun t ht => ?_⟩⟩
  have ht1 : 1 ≤ t := by linarith
  have hT : (X.physical t : ℝ) = t / (α:ℝ) := by rw [Speed.physical_coe X (by linarith), hX]
  have hle : t₀ ≤ (X.physical t : ℝ) := by
    rw [hT, le_div_iff₀ hα]
    nlinarith [α.2.2]
  have h1 := (h Ω X.law X.N X.B (hX ▸ X.clocks) (X.physical t) hle 0).1
  simp only [hT] at h1
  have hL : 0 ≤ scoreMAD X.law X.N X.B (X.physical t) 0 := integral_nonneg fun _ => abs_nonneg _
  rw [fluct_eq X t, show X.d = Real.sqrt (α:ℝ) by simp only [Diagram.d, hX]]
  exact growth_units hα α.2.2 hc ht1 hL h1

end TetrominoDeposition.Ages
