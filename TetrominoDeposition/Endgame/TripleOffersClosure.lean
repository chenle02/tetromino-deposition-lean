/-
Le Chen. A comparison uniform over all normalized threshold triples. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersMiddle
public import TetrominoDeposition.Endgame.TripleOffersSecond
public import TetrominoDeposition.Endgame.DoubleMomentsComparison

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

/-- The strict exponent gap also pays for rounding the second radius up. -/
lemma radius_fits {b : ℕ → ℝ} {ε d₀ : ℝ} (hs : Doubling.Scale b)
    (he : 0 < ε) (hd : ε < d₀) :
    ∀ᶠ n : ℕ in atTop, 0 < b n ∧ Doubling.radius b ε n ≤ window b d₀ n := by
  obtain ⟨_, _, hb⟩ := hs
  filter_upwards [hb, twice_power hd, eventually_ge_atTop 1] with n hn hh h₁
  have h₁' : 1 ≤ (n : ℝ) := by exact_mod_cast h₁
  have ht : 1 ≤ (n : ℝ) ^ ε * b n ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h₁' he.le) (one_le_pow₀ hn.1)
  refine ⟨zero_lt_one.trans_le hn.1, Nat.le_floor ?_⟩
  calc
    (Doubling.radius b ε n : ℝ) ≤ (n : ℝ) ^ ε * b n ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (zero_le_one.trans ht)).le
    _ ≤ 2 * (n : ℝ) ^ ε * b n ^ 2 := by linarith only [ht]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- Only q = 1 from the moment assumptions is needed for Fubini. -/
lemma offers_integrable {P : ℕ → Measure Three.Point} [∀ n, IsProbabilityMeasure (P n)]
    {ε : ℝ} (hp : Three.Moments P ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z, Integrable (Three.offer z) (P n) := by
  obtain ⟨_, _, h⟩ := hp 1 le_rfl
  filter_upwards [h] with n hn
  apply Three.offer_int
  intro i
  have hi := (hn i).1
  simp only [pow_one] at hi
  exact hi.mono' (continuous_apply i).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le)

lemma scaled_map {ρ : Measure Row} {μ : Gaussian.Law} {P : Measure Three.Point}
    {B : ℝ} {r : ℕ} {z : Three.Point} (h : P = (ρ.prod μ).map (triple B r))
    (hp : Integrable (Three.offer z) P) :
    Integrable (scaled B r z) (ρ.prod μ) ∧
      (∫ w, scaled B r z w ∂ρ.prod μ) = B * ∫ x, Three.offer z x ∂P := by
  rw [h] at hp ⊢
  have hm := (measurable_triple B r).aemeasurable (μ := ρ.prod μ)
  refine ⟨((integrable_map_measure hp.aestronglyMeasurable hm).mp hp).const_mul _, ?_⟩
  rw [integral_map hm hp.aestronglyMeasurable, ← integral_const_mul]
  rfl

end Offers

open Offers

/-- E:tt-three. The middle comparison constant survives division by the scale. -/
theorem tripleOffers : TripleOffers := by
  intro b d₀ ε e hs he hd _ μ _ ν _ ρ _ P Q _ _ hμ hν hcomp hsecond hP hQ
  obtain ⟨A, hA, ha⟩ := hcomp
  refine ⟨A, hA, ?_⟩
  filter_upwards [hμ, ha, hsecond, offers_integrable hP, offers_integrable hQ,
    radius_fits hs he hd] with n hp hc hrow hi hj hf
  obtain ⟨hne, hm, hm'⟩ := hrow
  have h : AtWindow (Gaussian.radius (window b d₀ n)) (μ n) ν
      (A * b n * (n : ℝ) ^ (-e)) := hc
  intro z
  obtain ⟨ix, hx⟩ := scaled_map hm (hi z)
  obtain ⟨iy, hy⟩ := scaled_map hm' (hj z)
  have ht := average ix iy (hne.mono fun _ hr =>
    scaled_gap h hp hν hf.1 (radius_mono hf.2) hr z)
  rw [hx, hy, ← mul_sub, abs_mul, abs_of_pos hf.1, mul_comm A, mul_assoc] at ht
  exact le_of_mul_le_mul_left ht hf.1

end TetrominoDeposition.Endgame
