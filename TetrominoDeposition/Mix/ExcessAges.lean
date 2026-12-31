/-
Le Chen. Proof: one slope for all later ages. At each age between an
anchor and the end of a flat interval the tilted maximum at this slope has the second moment
of E:mix-n-39-5, with a constant that is fixed before the ages and the space. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.ExcessScale
public import TetrominoDeposition.Mix.ExcessMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Excess

open Ages (Diagram)
open PathBins (PieceBound)

/-- The number of pieces per square of the slope parameter: C_b. -/
def pieceRate (c : ℝ) : ℝ := 8 / c ^ 2

/-- The lower bound per piece for the exponent: a_b / θ. -/
def pieceShare (c : ℝ) : ℝ := 1 / Real.sqrt (2 * (pieceRate c + 1))

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {δ s U A B : ℝ}

/-- What is known at the age t with the scale b, at the slope u. -/
structure Ready (X : Diagram S) (δ C p u t b : ℝ) : Prop where
  large : p ≤ u * b
  low : u * b ^ 2 ≤ t * gainAt X u
  up : (1 - δ) * (t * gainAt X u) ≤ u * b ^ 2
  mem : MemLp (tilt X u b t 0) 2 X.law
  square : ∫ ω, tilt X u b t 0 ω ^ 2 ∂X.law ≤ C ^ 2

/-- The anchor z₀ with the scale A₀ is at least H s, and the slope is p/A₀. Then all ages from z₀ to
the end of the flat interval are ready. -/
theorem ready_at (h : Flat X δ s U A B) {c F σ f G p z₀ A₀ t b : ℝ}
    (hc : 0 < c) (hF : 0 < F) (hσ : 0 < σ) (hf : 0 < f) (hG : 0 < G) (hp : 1 ≤ p)
    (hscale : ∀ r : ℝ, s ≤ r → ∃ a, IsScale X r a)
    (hpiece : ∀ r a : ℝ, s ≤ r → IsScale X r a → PieceBound X r a c F σ)
    (hflat : ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * b < |X.score 0 t 0 0 ω - t * X.speed 0|} ≤ G * Real.exp (-(f * z)) ∧
      X.law.real (startsFar X t (z * b ^ 2)) ≤ G * Real.exp (-(f * z)))
    (hz : IsScale X z₀ A₀) (h₁ : 2 * p ^ 2 * s ≤ z₀) (h₂ : (pieceRate c + 1) * p ^ 2 * s ≤ z₀)
    (ht : IsScale X t b) (hzt : z₀ ≤ t) (htU : t ≤ U) :
    Ready X δ (squareBound (level c F σ (pieceShare c)) 1 (2 * G) f) p (p / A₀) t b := by
  have hs0 := age_pos h.low
  have ht0 := age_pos ht
  have hz0 := age_pos hz
  have hA0 := scale_pos hz
  have hb := scale_pos ht
  have hp0 : 0 < p := by linarith
  have hu : 0 < p / A₀ := by positivity
  have hAb := scale_mono hz ht hzt
  have hsz : s ≤ z₀ := (le_mul_of_one_le_left hs0.le (by nlinarith)).trans h₁
  have hzU := hzt.trans htU
  have hR : 0 < pieceRate c := by unfold pieceRate; positivity
  -- the age whose scale is the inverse slope
  have hAA : A ≤ 1 / (p / A₀) := by
    have hsq := h.square h.low hz le_rfl hzU h₁
    rw [one_div_div, le_div_iff₀ hp0]
    refine le_of_sq_le_sq ?_ hA0.le
    rw [mul_pow]
    linarith
  obtain ⟨v, hv⟩ := scale_exists (X := X) (h.low.1.trans hAA)
  have hvz : v ≤ z₀ := by
    refine age_mono hv hz ?_
    rw [one_div_div]
    exact div_le_self hA0.le hp
  obtain ⟨-, hup, hlow⟩ := h.slope hu hv ht (age_mono h.low hv hAA) (hvz.trans hzU)
    (hsz.trans hzt) htU
  have hlarge : p ≤ p / A₀ * b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA0]
    gcongr
  -- the pieces
  set P := p / A₀ * b with hP
  have hP1 : 1 ≤ P := hp.trans hlarge
  let n := ⌈pieceRate c * P ^ 2⌉₊
  have hn₁ : pieceRate c * P ^ 2 ≤ n := Nat.le_ceil _
  have hn₂ : (n:ℝ) ≤ (pieceRate c + 1) * P ^ 2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ pieceRate c * P ^ 2 by positivity)).le
    have h1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
    calc (n:ℝ) ≤ pieceRate c * P ^ 2 + 1 := this
      _ ≤ _ := by linarith
  have hn : 1 ≤ n := Nat.ceil_pos.2 (by positivity)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hPt : P ^ 2 * z₀ ≤ p ^ 2 * t := by
    have := ratio_anti hz ht hAb
    rw [div_le_div_iff₀ ht0 hz0] at this
    rw [hP, mul_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg p]
  have hr : s ≤ t / n := by
    rw [le_div_iff₀ hn0]
    refine le_of_mul_le_mul_left ?_ (show 0 < p ^ 2 by positivity)
    calc p ^ 2 * (s * n) ≤ p ^ 2 * (s * ((pieceRate c + 1) * P ^ 2)) := by gcongr
      _ = P ^ 2 * ((pieceRate c + 1) * p ^ 2 * s) := by ring
      _ ≤ P ^ 2 * z₀ := by gcongr
      _ ≤ _ := hPt
  have htn : (n:ℝ) * (t / n) = t := mul_div_cancel₀ _ hn0.ne'
  obtain ⟨a, ha⟩ := hscale _ hr
  have ha0 := scale_pos ha
  have hsq : (n:ℝ) * a ^ 2 ≤ 2 * b ^ 2 := h.square ha ht hr htU htn.le
  have hua : p / A₀ * a ≤ c / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < pieceRate c * b ^ 2 by positivity)
    calc pieceRate c * b ^ 2 * (p / A₀ * a) ^ 2 = pieceRate c * P ^ 2 * a ^ 2 := by rw [hP]; ring
      _ ≤ n * a ^ 2 := by gcongr
      _ ≤ 2 * b ^ 2 := hsq
      _ = _ := by unfold pieceRate; field_simp; norm_num
  have hκ : 0 < pieceShare c := by unfold pieceShare; positivity
  have hκ2 : pieceShare c ^ 2 * (2 * (pieceRate c + 1)) = 1 := by
    rw [pieceShare, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    exact one_div_mul_cancel (by positivity)
  have hκn : pieceShare c * n ≤ p / A₀ * b ^ 2 / a := by
    rw [le_div_iff₀ ha0]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (pieceShare c * n * a) ^ 2 = pieceShare c ^ 2 * (n * (n * a ^ 2)) := by ring
      _ ≤ pieceShare c ^ 2 * ((pieceRate c + 1) * P ^ 2 * (2 * b ^ 2)) := by gcongr
      _ = pieceShare c ^ 2 * (2 * (pieceRate c + 1)) * (P * b) ^ 2 := by ring
      _ = (p / A₀ * b ^ 2) ^ 2 := by rw [hκ2, hP]; ring
  obtain ⟨hm, h2⟩ := tilt_moment (hs0.le.trans hr) ha0 hc hF hσ (hpiece _ _ hr ha) hn htn.symm hu
    hb hP1 hua hκ hκn hf hG hflat
  exact ⟨hlarge, hlow (hvz.trans hzt), hup, hm, h2⟩

end TetrominoDeposition.Mix.Excess
