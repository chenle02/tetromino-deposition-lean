/-
Le Chen. An upper bound for the sticky envelope, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Center
public import TetrominoDeposition.Ages.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

/-- For s below the cutoff M, compare at M and pay at most M^θ.
In both cases use the lower ratio only at ages at least M. -/
lemma one_age {B : ℝ → ℝ} {M s r p c θ L : ℝ}
    (hM : 1 ≤ M) (hs : 1 ≤ s) (hmr : M ≤ r) (hsr : s ≤ r)
    (hc : 0 < c) (hθ : 0 < θ) (hp : θ ≤ p) (hL : 0 ≤ L)
    (hb : 1 ≤ B (max M s))
    (ratio : c * (r / max M s) ^ p ≤ B r / B (max M s)) :
    (1 + L * B (max M s)) * (r/s)^θ ≤ (1+L) * M^θ / c * B r := by
  let w := max M s
  have hM' := zero_lt_one.trans_le hM
  have hs' := zero_lt_one.trans_le hs
  have hw : 0 < w := hM'.trans_le (le_max_left _ _)
  have hr := hM'.trans_le hmr
  have hw' : w ≤ r := max_le hmr hsr
  have hwB : 0 < B w := zero_lt_one.trans_le hb
  have hprod : w ≤ M * s :=
    max_le (le_mul_of_one_le_right hM'.le hs) (le_mul_of_one_le_left hs'.le hM)
  have hpow : (r/s)^θ ≤ M^θ * (r/w)^p := by
    calc
      (r/s)^θ ≤ (M * (r/w))^θ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hθ.le
        calc
          r/s = w * (r/(s*w)) := by field_simp
          _ ≤ (M*s) * (r/(s*w)) := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = M * (r/w) := by field_simp
      _ = M^θ * (r/w)^θ := Real.mul_rpow hM'.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ((one_le_div hw).mpr hw') hp) (by positivity)
  have hrat : c * (r/w)^p * B w ≤ B r := (le_div_iff₀ hwB).mp ratio
  calc
    _ ≤ ((1+L) * B w) * (M^θ * (r/w)^p) := by
      apply mul_le_mul _ hpow (by positivity) (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add hb le_rfl
    _ = (1+L) * M^θ / c * (c * (r/w)^p * B w) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)

variable {Ω : Type u} [MeasurableSpace Ω] {X : Diagram Ω}

lemma envelope_le {a c C θ M p k L r : ℝ} {B : ℝ → ℝ}
    (bounds : X.ScoreBounds a c C) (ha : 0 < a) (hθ : 0 < θ) (hp : θ ≤ p)
    (hk : 0 < k) (hL : 0 ≤ L) (hM : 1 ≤ M)
    (hb : ∀ w, M ≤ w → 1 ≤ B w)
    (ratio : ∀ w r, M ≤ w → w ≤ r → k * (r/w)^p ≤ B r / B w)
    (tail : ∀ s w : ℝ, 1 ≤ s → s ≤ w → M ≤ w →
      X.fluct ((X.α : ℝ)*s) 0 ≤ L * B w)
    (hr : M ≤ r) (hT : 1 ≤ (X.α : ℝ) * r) :
    X.envelope 0 θ ((X.α : ℝ)*r) ≤ (1+L) * M^θ / k * B r := by
  obtain ⟨x, hx, he⟩ := Diagram.envelope_attained (θ := θ) bounds
    (show |(0 : ℝ)| ≤ a by simpa only [abs_zero] using ha.le) hT
  let s := x / (X.α : ℝ)
  have hs : 1 ≤ s := (one_le_div X.pos).mpr (X.α.2.2.trans hx.1)
  have hsr : s ≤ r := (div_le_iff₀ X.pos).mpr (by rw [mul_comm]; exact hx.2)
  have hx' : x = (X.α : ℝ) * s := (mul_div_cancel₀ x X.pos.ne').symm
  rw [he, hx', mul_div_mul_left _ _ X.pos.ne']
  refine le_trans ?_ (one_age hM hs hr hsr hk hθ hp hL
    (hb _ (le_max_left M s)) (ratio _ _ (le_max_left M s) (max_le hr hsr)))
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (tail _ _ hs (le_max_right M s) (le_max_left M s)))
    (Real.rpow_nonneg (div_nonneg (zero_le_one.trans (hM.trans hr)) (zero_le_one.trans hs)) _)

end TetrominoDeposition.Cell.Recent
