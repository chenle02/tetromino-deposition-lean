/-
Le Chen. Polynomial moments of the total mass, from the price cap and the tails of the
sizes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesCuts
public import TetrominoDeposition.Exchange.TimesTails

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

lemma power_sum {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 1 ≤ q) :
    (x+y) ^ q ≤ 2 ^ (q-1) * (x ^ q + y ^ q) := by
  lift x to NNReal using hx
  lift y to NNReal using hy
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow x y hq

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Sample

variable {s : Sample Ω} (hs : s.Regular)
include hs

lemma Regular.price_nonneg (o : Cut) (ω : Ω) : 0 ≤ s.price o ω :=
  (hs.capped_nonneg 1 o ω one_pos).trans (hs.capped_le 1 o ω one_pos)

lemma Regular.weight_nonneg (o : Cut) (ω : Ω) : 0 ≤ s.weight o ω :=
  add_nonneg (hs.price_nonneg o ω) (hs.meeting_nonneg o ω)

lemma Regular.weight_meas : Measurable (Function.uncurry s.weight) :=
  hs.price.add hs.meeting

lemma Regular.mass_meas (α N : ℝ) (A : Set Cut) : Measurable (s.mass (cuts α N) A) :=
  (hs.weight_meas.ennreal_ofReal).lintegral_prod_left'

/-- The bound holding with no exceptional event. -/
lemma Regular.mass_crude {α N : ℝ} (h1 : α ≤ 1) (hN : 0 ≤ N) {ω : Ω}
    (h : ∀ᵐ o ∂cuts α N, 0 < s.weight o ω →
      s.price o ω ≤ 16 * (2 + s.steps ω) ^ 2 ∧ s.meeting o ω ≤ 2 ∧
        |(o.2 : ℝ)| ≤ s.reach ω + 1) :
    s.mass (cuts α N) univ ω ≤
      ENNReal.ofReal (34 * N * (2 + (s.reach ω + s.steps ω)) ^ 3) := by
  obtain ⟨hK, hJ⟩ := hs.sizes ω
  have hb := cuts_bounded (α := α) (N := N) (r := s.reach ω + 1) (by linarith)
    (f := fun o => ENNReal.ofReal (s.weight o ω))
    (c := ENNReal.ofReal (16 * (2 + s.steps ω) ^ 2 + 2)) (by
      filter_upwards [h] with o ho h0
      obtain ⟨a, b, c⟩ := ho (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h0))
      exact ⟨ENNReal.ofReal_le_ofReal (add_le_add a b), c⟩)
  rw [mass, Measure.restrict_univ]
  refine hb.trans ?_
  calc _ ≤ ENNReal.ofReal (16 * (2 + s.steps ω) ^ 2 + 2) *
        (1 * ENNReal.ofReal N * ENNReal.ofReal (2 * (s.reach ω + 1) + 1)) := by
        gcongr; exact ENNReal.ofReal_le_one.mpr h1
    _ = ENNReal.ofReal ((16 * (2 + s.steps ω) ^ 2 + 2) *
        (N * (2 * (s.reach ω + 1) + 1))) := by
        rw [one_mul, ← ENNReal.ofReal_mul hN, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        set u := 2 + (s.reach ω + s.steps ω)
        have hu : 2 ≤ u := by simp only [u]; linarith
        have h2 : (2 + s.steps ω) ^ 2 ≤ u ^ 2 := by
          gcongr; simp only [u]; linarith
        have h3 : 16 * (2 + s.steps ω) ^ 2 + 2 ≤ 17 * u ^ 2 := by nlinarith
        have h4 : 2 * (s.reach ω + 1) + 1 ≤ 2 * u := by simp only [u]; linarith
        calc _ ≤ 17 * u ^ 2 * (N * (2 * u)) := by gcongr
          _ = _ := by ring

end Sample

namespace Family

variable {F : Family Ω} {P : Measure Ω}

lemma horizon_ge (hζ : 0 < F.ζ) : ∀ᶠ n : ℕ in atTop, 1 ≤ F.N n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.one_le_rpow (by exact_mod_cast hn) (by linarith)

/-- Every moment of T_N is at most a power of N. -/
lemma crude_moment [IsProbabilityMeasure P] (h1 : F.α ≤ 1) (hζ : 0 < F.ζ)
    (hR : ∀ n l, (F.sample n l).Regular) (hT : F.SizeTails P) (hC : F.PriceCap P)
    {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ F.Uniformly fun n s =>
      ∫⁻ ω, s.mass (F.ν n) univ ω ^ p ∂P ≤ ENNReal.ofReal (C * F.N n ^ (4*p)) := by
  obtain ⟨c, C, hc, hC0, hT⟩ := hT
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ 3*p := by linarith
  obtain ⟨K, hK, hY⟩ := excess_moment (C := C) hc hq
  refine ⟨34 ^ p * (2 ^ (3*p-1) * ((2+C) ^ (3*p) + K)), by positivity, ?_⟩
  filter_upwards [hT, hC, F.horizon_ge hζ] with n hT hC hN l hl
  have hs := hR n l
  set s := F.sample n l
  set N := F.N n
  have hN0 : 0 ≤ N := by linarith
  have hV : Measurable fun ω => s.reach ω + s.steps ω := hs.reach.add hs.steps
  have hY := hY P (fun ω => s.reach ω + s.steps ω) (C*N) hV (hT l hl)
  let Y : Ω → ℝ := fun ω => max (s.reach ω + s.steps ω - C*N) 0
  have hpoint : ∀ᵐ ω ∂P, s.mass (F.ν n) univ ω ^ p ≤
      ENNReal.ofReal ((34*N) ^ p * 2 ^ (3*p-1)) *
        (ENNReal.ofReal ((2+C*N) ^ (3*p)) + ENNReal.ofReal (Y ω ^ (3*p))) := by
    filter_upwards [hC l hl] with ω hω
    obtain ⟨ha, hb⟩ := hs.sizes ω
    have hY0 : 0 ≤ Y ω := le_max_right _ _
    have hle : 2 + (s.reach ω + s.steps ω) ≤ (2+C*N) + Y ω := by
      have : s.reach ω + s.steps ω - C*N ≤ Y ω := le_max_left _ _
      linarith
    have hsum : ((2+C*N) + Y ω) ^ (3*p) ≤
        2 ^ (3*p-1) * ((2+C*N) ^ (3*p) + Y ω ^ (3*p)) :=
      power_sum (by positivity) hY0 hq
    calc _ ≤ ENNReal.ofReal (34 * N * (2 + (s.reach ω + s.steps ω)) ^ 3) ^ p := by
          gcongr; exact hs.mass_crude h1 hN0 hω
      _ = ENNReal.ofReal ((34 * N * (2 + (s.reach ω + s.steps ω)) ^ 3) ^ p) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le
      _ ≤ ENNReal.ofReal ((34*N) ^ p * (2 ^ (3*p-1) *
            ((2+C*N) ^ (3*p) + Y ω ^ (3*p)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]
          gcongr
          refine le_trans ?_ hsum
          push_cast
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((34*N) ^ p * 2 ^ (3*p-1)) *
        (ENNReal.ofReal ((2+C*N) ^ (3*p)) + ENNReal.ofReal (Y ω ^ (3*p))) ∂P :=
        lintegral_mono_ae hpoint
    _ = ENNReal.ofReal ((34*N) ^ p * 2 ^ (3*p-1)) *
        (ENNReal.ofReal ((2+C*N) ^ (3*p)) + ∫⁻ ω, ENNReal.ofReal (Y ω ^ (3*p)) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal ((34*N) ^ p * 2 ^ (3*p-1)) *
        (ENNReal.ofReal ((2+C*N) ^ (3*p)) + ENNReal.ofReal K) := by gcongr
    _ = ENNReal.ofReal ((34*N) ^ p * 2 ^ (3*p-1) * ((2+C*N) ^ (3*p) + K)) := by
        rw [← ENNReal.ofReal_add (by positivity) hK.le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (2+C*N) ^ (3*p) ≤ (2+C) ^ (3*p) * N ^ (3*p) := by
          rw [← Real.mul_rpow (by positivity) hN0]
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          nlinarith
        have h3 : 1 ≤ N ^ (3*p) := Real.one_le_rpow hN (by positivity)
        have h4 : (2+C*N) ^ (3*p) + K ≤ ((2+C) ^ (3*p) + K) * N ^ (3*p) := by nlinarith
        have h5 : N ^ (4*p) = N ^ p * N ^ (3*p) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
        rw [Real.mul_rpow (by norm_num) hN0, h5]
        calc _ ≤ 34 ^ p * N ^ p * 2 ^ (3*p-1) * (((2+C) ^ (3*p) + K) * N ^ (3*p)) := by gcongr
          _ = _ := by ring

end Family

end TetrominoDeposition.Exchange
