/-
Le Chen. T:fixed-space, the elementary part: real orders from integer orders at one scale, the
second difference of an even power, and lower bounds from the second moment. Book, Chapter 15.
-/
module

public import Mathlib.Analysis.Convex.Integral
public import TetrominoDeposition.Cell.PowerWeights

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.FixedSpaceProof

open Competition

/-- One power at the scale s is below the constant one and any higher power. -/
lemma scale_power {x s p : ℝ} {n : ℕ} (hx : 0 ≤ x) (hs : 0 < s) (hp : 0 ≤ p) (hn : p ≤ n) :
    x ^ p ≤ s ^ p * (1 + x ^ n / s ^ n) := by
  have hy : 0 ≤ x / s := by positivity
  have e : x ^ p = s ^ p * (x / s) ^ p := by
    rw [← Real.mul_rpow hs.le hy, mul_div_cancel₀ _ hs.ne']
  rw [e, ← div_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz : 0 ≤ (x / s) ^ n := by positivity
  rcases le_total (x / s) 1 with h | h
  · linarith [Real.rpow_le_one hy h hp]
  · have h2 := Real.rpow_le_rpow_of_exponent_le h hn
    rw [Real.rpow_natCast] at h2
    linarith

/-- Real orders of a weighted series, from the orders zero and n at the scale s. -/
lemma series_real {g : ℤ → ℝ} (hg : ∀ a, 0 ≤ g a) {s C D p : ℝ} {n : ℕ} (hs : 0 < s)
    (h0 : Summable g) (h0' : ∑' a, g a ≤ C)
    (h1 : Summable fun a : ℤ => (1 + |(a:ℝ)|) ^ n * g a)
    (h1' : ∑' a : ℤ, (1 + |(a:ℝ)|) ^ n * g a ≤ D * s ^ n) (hp : 0 ≤ p) (hn : p ≤ n) :
    Summable (fun a : ℤ => (1 + |(a:ℝ)|) ^ p * g a) ∧
      ∑' a : ℤ, (1 + |(a:ℝ)|) ^ p * g a ≤ (C + D) * s ^ p := by
  have hb : ∀ a : ℤ, (1 + |(a:ℝ)|) ^ p * g a ≤
      s ^ p * (g a + (1 + |(a:ℝ)|) ^ n * g a / s ^ n) := fun a => by
    refine (mul_le_mul_of_nonneg_right (scale_power (by positivity) hs hp hn) (hg a)).trans_eq ?_
    ring
  have hS := (h0.add (h1.div_const (s ^ n))).mul_left (s ^ p)
  have hs1 := hS.of_nonneg_of_le (fun a => mul_nonneg (by positivity) (hg a)) hb
  refine ⟨hs1, (hs1.tsum_le_tsum hb hS).trans ?_⟩
  rw [tsum_mul_left, h0.tsum_add (h1.div_const _), tsum_div_const, mul_comm (C + D)]
  have hsn : 0 < s ^ n := by positivity
  have := (div_le_iff₀ hsn).2 h1'
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- Real orders of a moment, from the order n at the scale s. -/
lemma moment_real (hY : AEMeasurable Y P) {s D q : ℝ} {n : ℕ} (hs : 0 < s)
    (h1 : Integrable (fun ω => |Y ω| ^ n) P) (h1' : ∫ ω, |Y ω| ^ n ∂P ≤ D * s ^ n)
    (hq : 0 ≤ q) (hn : q ≤ n) :
    Integrable (fun ω => |Y ω| ^ q) P ∧ ∫ ω, |Y ω| ^ q ∂P ≤ (1 + D) * s ^ q := by
  have hb : ∀ ω, |Y ω| ^ q ≤ s ^ q * (1 + |Y ω| ^ n / s ^ n) := fun ω =>
    scale_power (abs_nonneg _) hs hq hn
  have hS : Integrable (fun ω => s ^ q * (1 + |Y ω| ^ n / s ^ n)) P :=
    ((integrable_const (1:ℝ)).add (h1.div_const _)).const_mul _
  have hi : Integrable (fun ω => |Y ω| ^ q) P :=
    hS.mono' ((continuous_abs.measurable.comp_aemeasurable
      hY).pow_const q).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hb ω)
  refine ⟨hi, (integral_mono hi hS hb).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (h1.div_const _), integral_div]
  simp only [integral_const, probReal_univ, one_smul]
  rw [mul_comm]
  have hsn : 0 < s ^ n := by positivity
  have := (div_le_iff₀ hsn).2 h1'
  gcongr

omit [IsProbabilityMeasure P] in
/-- The first moment from below, by the second and the fourth. -/
lemma first_lower {s c D : ℝ} (hs : 0 < s) (hc : 0 < c) (hD : 0 < D)
    (i1 : Integrable (fun ω => |Y ω|) P) (i2 : Integrable (fun ω => Y ω ^ 2) P)
    (i4 : Integrable (fun ω => |Y ω| ^ 4) P)
    (h2 : c * s ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂P) (h4 : ∫ ω, |Y ω| ^ 4 ∂P ≤ D * s ^ 4) :
    c / (2 * √(2 * D / c)) * s ≤ ∫ ω, |Y ω| ∂P := by
  set l := √(2 * D / c)
  have hl : 0 < l := by positivity
  have hl2 : l ^ 2 = 2 * D / c := Real.sq_sqrt (by positivity)
  have hb : ∀ ω, Y ω ^ 2 ≤ l * s * |Y ω| + |Y ω| ^ 4 / (l * s) ^ 2 := fun ω => by
    have h0 := abs_nonneg (Y ω)
    rw [← sq_abs]
    rcases le_total |Y ω| (l * s) with h | h
    · have : 0 ≤ |Y ω| ^ 4 / (l * s) ^ 2 := by positivity
      nlinarith
    · have h3 : |Y ω| ^ 2 ≤ |Y ω| ^ 4 / (l * s) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc |Y ω| ^ 2 * (l * s) ^ 2 ≤ |Y ω| ^ 2 * |Y ω| ^ 2 := by gcongr
          _ = |Y ω| ^ 4 := by ring
      have : 0 ≤ l * s * |Y ω| := by positivity
      linarith
  have h := integral_mono i2 ((i1.const_mul (l * s)).add (i4.div_const ((l * s) ^ 2))) hb
  simp only [Pi.add_apply] at h
  rw [integral_add (i1.const_mul _) (i4.div_const _), integral_const_mul, integral_div] at h
  have h5 : (∫ ω, |Y ω| ^ 4 ∂P) / (l * s) ^ 2 ≤ c / 2 * s ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_pow, hl2]
    refine h4.trans_eq ?_
    field_simp
  have h6 : c / 2 * s ^ 2 ≤ l * s * ∫ ω, |Y ω| ∂P := by linarith
  have h7 : c / 2 * s ≤ l * ∫ ω, |Y ω| ∂P := by
    refine le_of_mul_le_mul_right ?_ hs
    linarith
  calc c / (2 * l) * s = c / 2 * s / l := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ hl]; linarith

/-- The square of the mean modulus is at most the second moment. -/
lemma first_sq (i1 : Integrable (fun ω => |Y ω|) P) (i2 : Integrable (fun ω => Y ω ^ 2) P) :
    (∫ ω, |Y ω| ∂P) ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂P := by
  set m := ∫ ω, |Y ω| ∂P
  have h : ∫ ω, (2 * m * |Y ω| - m ^ 2) ∂P ≤ ∫ ω, Y ω ^ 2 ∂P :=
    integral_mono ((i1.const_mul _).sub (integrable_const _)) i2 fun ω => by
      have := sq_nonneg (|Y ω| - m)
      have h2 := sq_abs (Y ω)
      dsimp only
      nlinarith
  rw [integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 2 * m * m - m ^ 2 ≤ _ at h
  linarith

/-- T(p) from below, by the second moment of 1 + |Y|. -/
lemma scale_lower {s c p : ℝ} (hs : 0 < s) (hc : 0 < c) (hp : 0 ≤ p)
    (i2 : Integrable (fun ω => (1 + |Y ω|) ^ 2) P)
    (ip : Integrable (fun ω => (1 + |Y ω|) ^ (p + 2)) P)
    (h2 : c * s ^ 2 ≤ ∫ ω, (1 + |Y ω|) ^ 2 ∂P) :
    c ^ (p / 2) * s ^ p ≤ (∫ ω, (1 + |Y ω|) ^ (p + 2) ∂P) ^ (p / (p + 2)) := by
  have hp2 : 0 < p + 2 := by linarith
  have e : ∀ ω, ((1 + |Y ω|) ^ 2) ^ ((p + 2) / 2) = (1 + |Y ω|) ^ (p + 2) := fun ω => by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hr : 1 ≤ (p + 2) / 2 := by linarith
  have hj := ConvexOn.map_integral_le (μ := P) (convexOn_rpow hr)
    (f := fun ω => (1 + |Y ω|) ^ 2)
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (.of_forall fun ω => by simp only [mem_Ici]; positivity) i2
    (ip.congr (.of_forall fun ω => (e ω).symm))
  simp only [e] at hj
  have h3 := (Real.rpow_le_rpow (by positivity) h2 (by linarith : 0 ≤ (p + 2) / 2)).trans hj
  refine le_trans (le_of_eq ?_)
    (Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ p / (p + 2)))
  rw [← Real.rpow_mul (by positivity), show (p + 2) / 2 * (p / (p + 2)) = p / 2 by field_simp,
    Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
  congr 2; push_cast; ring

/-- The second difference of an even power is at least a power of 1 + a². -/
lemma curvature_lower (k : ℕ) (a : ℤ) : 2 * (1 + (a:ℝ) ^ 2) ^ k ≤ curvature (2 * k + 2) a := by
  set w : ℝ := 1 + (a:ℝ) ^ 2 with hw
  have hw0 : 0 ≤ (a:ℝ) ^ 2 := sq_nonneg _
  have h := (convexOn_pow (k + 1)).2 (mem_Ici.2 (sq_nonneg ((a:ℝ) + 1)))
    (mem_Ici.2 (sq_nonneg ((a:ℝ) - 1))) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2 * ((a:ℝ) + 1) ^ 2 + 1/2 * ((a:ℝ) - 1) ^ 2 = w by rw [hw]; ring,
    ← pow_mul, ← pow_mul] at h
  have h2 : ((a:ℝ) ^ 2) ^ (k + 1) + w ^ k ≤ w ^ (k + 1) := by
    have h3 : ((a:ℝ) ^ 2) ^ k ≤ w ^ k := pow_le_pow_left₀ hw0 (by rw [hw]; linarith) k
    have h4 := mul_le_mul_of_nonneg_right h3 hw0
    rw [pow_succ, pow_succ w, show w ^ k * w = w ^ k * (a:ℝ) ^ 2 + w ^ k by
      nth_rewrite 2 [hw]; ring]
    linarith
  rw [← pow_mul] at h2
  unfold curvature
  rw [show 2 * k + 2 = 2 * (k + 1) by ring]
  linarith

/-- The weight of order n is paid by the second difference of order 2n + 2. -/
lemma weight_curvature (n : ℕ) (a : ℤ) :
    (1 + |(a:ℝ)|) ^ n ≤ 2 ^ n * curvature (2 * n + 2) a := by
  have h1 : (1 + |(a:ℝ)|) ^ n ≤ (1 + |(a:ℝ)|) ^ (2 * n) :=
    pow_le_pow_right₀ (by linarith [abs_nonneg (a:ℝ)]) (by omega)
  have h2 : (1 + |(a:ℝ)|) ^ 2 ≤ 2 * (1 + (a:ℝ) ^ 2) := by
    nlinarith [sq_abs (a:ℝ), sq_nonneg (1 - |(a:ℝ)|)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 n
  rw [← pow_mul, mul_pow] at h3
  have h4 : (1 + (a:ℝ) ^ 2) ^ n ≤ curvature (2 * n + 2) a :=
    le_trans (by linarith [show 0 ≤ (1 + (a:ℝ) ^ 2) ^ n by positivity]) (curvature_lower n a)
  exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))

end TetrominoDeposition.Cell.FixedSpaceProof
