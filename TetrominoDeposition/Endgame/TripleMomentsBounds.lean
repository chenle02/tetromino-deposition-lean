/-
Le Chen. Physical moment bounds at a common scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMomentsTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame.Triple

def size (b : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (ε / 2) * b n

/-- A gain, a walk endpoint or a restriction loss fits the common scale
up to a factor two. The factor allows rounding the radius upwards. -/
def Below (u v : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 0 ≤ u n ∧ u n ≤ 2 * v n

lemma scale_bounds {b : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (hs : Doubling.Scale b) :
    Below b (size b ε) ∧
    Below (fun n => Real.sqrt (Doubling.radius b ε n)) (size b ε) ∧
    Below (fun _ => 1) (size b ε) := by
  obtain ⟨_, _, hb⟩ := hs
  have h : ∀ᶠ n : ℕ in atTop, 1 ≤ b n ∧ b n ≤ size b ε n := by
    filter_upwards [hb, eventually_ge_atTop 1] with n hn hn'
    have ht : 1 ≤ (n : ℝ) := by exact_mod_cast hn'
    exact ⟨hn.1, le_mul_of_one_le_left (by linarith [hn.1])
      (Real.one_le_rpow ht (half_pos he).le)⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h] with n hn
    constructor <;> linarith [hn.1, hn.2]
  · filter_upwards [h] with n hn
    have h₁ := hn.1.trans hn.2
    have hsq : size b ε n ^ 2 = (n : ℝ) ^ ε * b n ^ 2 := by
      rw [size, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hr : (Doubling.radius b ε n : ℝ) < size b ε n ^ 2 + 1 := by
      rw [Doubling.radius, ← hsq]
      exact Nat.ceil_lt_add_one (sq_nonneg _)
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩⟩
  · filter_upwards [h] with n hn
    exact ⟨zero_le_one, by linarith [hn.1, hn.2]⟩

variable {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
  {u v : ℕ → ℝ} {f g : Ω → ℝ}

/-- Unnormalized observables. Each order has its own constant and threshold. -/
def Growth (μ : ℕ → Measure Ω) (u : ℕ → ℝ) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    Integrable (fun x => |f x| ^ q) (μ n) ∧
    (∫ x, |f x| ^ q ∂μ n) ≤ C * (u n) ^ q

lemma AtScale.growth {ι : Type} {ν : ℕ → Measure (ι → ℝ)} {i : ι}
    (hi : AtScale ν i u) (hu : Below u v) : Growth ν v (fun x => x i) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  intro q hq
  obtain ⟨C, hC, hc⟩ := hi q hq
  refine ⟨C * 2 ^ q, by positivity, ?_⟩
  filter_upwards [hc, hu] with n hn hv
  refine ⟨hn.1, hn.2.trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 q) hC.le

lemma Growth.add (hf : Growth μ u f) (hg : Growth μ u g) :
    Growth μ u (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro q hq
  obtain ⟨A, hA, ha⟩ := hf.2 q hq
  obtain ⟨B, hB, hb⟩ := hg.2 q hq
  refine ⟨2 ^ (q - 1) * (A + B), by positivity, ?_⟩
  filter_upwards [ha, hb] with n ha hb
  have hle (x : Ω) : |f x + g x| ^ q ≤
      2 ^ (q - 1) * (|f x| ^ q + |g x| ^ q) :=
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) q)
  have hp : Integrable (fun x => 2 ^ (q - 1) * (|f x| ^ q + |g x| ^ q)) (μ n) :=
    (ha.1.add hb.1).const_mul _
  have hi : Integrable (fun x => |f x + g x| ^ q) (μ n) :=
    hp.mono_nonneg ((continuous_abs.measurable.comp (hf.1.add hg.1)).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hle)
  refine ⟨hi, (integral_mono hi hp hle).trans ?_⟩
  rw [integral_const_mul, integral_add ha.1 hb.1, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add ha.2 hb.2) (by positivity)

lemma Growth.sub (hf : Growth μ u f) (hg : Growth μ u g) :
    Growth μ u (fun x => f x - g x) := by
  have hn : Growth μ u (fun x => -g x) := by
    refine ⟨hg.1.neg, ?_⟩
    simpa only [abs_neg] using hg.2
  simpa only [sub_eq_add_neg] using hf.add hn

end TetrominoDeposition.Endgame.Triple
