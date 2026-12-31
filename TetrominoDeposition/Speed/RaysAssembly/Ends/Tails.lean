/-
Le Chen. A2 (AffineEnds), part 6: exponential tails of the straight winner on scale D, in
sticky units, from AffineTails at slope u/d (both parts). Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Ends.Units

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

namespace Rays.Ends

universe v

/-- With K = 1 + 4d/h: outside probability 2C e^{−cz}, the winner's centred
score is at least −K z D and its start lies within K z D of Tν. -/
lemma winner_tails (hAT : AffineTails.{v}) {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
    {l r u ν h : ℝ} (hp : Piece X l r u ν h) (hD1 : ∀ T, (X.α : ℝ) ≤ T → 1 ≤ D X u T) :
    ∃ K C c : ℝ, 0 < K ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, 1 ≤ z →
      X.law.real {ω | ¬ (-(X.score 0 T u 0 ω - T * X.speed u) ≤ K * z * D X u T ∧
        |(wstart X u T ω : ℝ) - T * ν| ≤ K * z * D X u T)} ≤ 2 * C * Real.exp (-(c * z)) := by
  have hd := X.d_pos
  have hα := X.pos
  have hd1 := d_le_one X
  have hh := hp.pos
  obtain ⟨C, c, T₀, hC, hc, -, hmain⟩ := hAT X.α hα (u / X.d) (ν * X.α) (h / X.d)
    (div_pos hh hd) ((div_le_one hd).2 hp.small)
  refine ⟨1 + 4 * X.d / h, C, c, by positivity, hC, hc, ?_⟩
  filter_upwards [eventually_ge_atTop ((X.α : ℝ) * T₀), eventually_ge_atTop (X.α : ℝ)]
    with T hT hTα
  have hT0 : 0 ≤ T := by linarith
  have hTp : T₀ ≤ T / X.α := (le_div_iff₀ hα).2 (by linarith)
  have hs : (X.physical T : ℝ) ≤ T / X.α := (physical_coe X hT0).le
  have hD := hD1 T hTα
  obtain ⟨h1, h2⟩ := hmain Ω X.law X.N X.B X.clocks (velocity_affine X hp) (T / X.α) hTp
    (X.physical T) hs
  intro z hz
  set Dv := D X u T with hDv
  set E1 := {ω | ∃ (a : Time) (x y q : ℤ), a ≤ X.physical T ∧ (0 : ℝ) ≤ y ∧ (y : ℝ) ≤ 0 + Dv ∧
      passage (X.N ω) (marks (X.B ω)) a (X.physical T) x y = q ∧
      z * Dv < (q : ℝ) + u / X.d * ((x : ℝ) - y) - ((X.physical T : ℝ) - a) *
        velocity X.law X.N (marks ∘ X.B) (u / X.d) +
        h / X.d / 2 * |(x : ℝ) - y - ν * X.α * ((X.physical T : ℝ) - a)|}
  set E2 := {ω | affineScore X.law X.N X.B (u / X.d) (ν * X.α) 0 0 (X.physical T) ω < -(z * Dv)}
  set N0 := {ω | ¬ (good (X.N ω) ∧ exactDepth (X.N ω))}
  have hE1 : X.law.real E1 ≤ C * Real.exp (-(c * z)) := h1 0 z hz
  have hE2 : X.law.real E2 ≤ C * Real.exp (-(c * z)) := h2 z hz
  have hN0 : X.law.real N0 = 0 := by
    simp only [measureReal_def, ENNReal.toReal_eq_zero_iff]
    exact Or.inl (ae_iff.1 (clocks_ae X))
  have hsub : {ω | ¬ (-(X.score 0 T u 0 ω - T * X.speed u) ≤ (1 + 4 * X.d / h) * z * Dv ∧
      |(wstart X u T ω : ℝ) - T * ν| ≤ (1 + 4 * X.d / h) * z * Dv)} ⊆ E1 ∪ E2 ∪ N0 := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨n1, n2⟩, n0⟩ := hcon
    have hg : good (X.N ω) ∧ exactDepth (X.N ω) := by
      simpa [N0] using n0
    obtain ⟨k, hk, hS⟩ := winner X hg.1 hg.2 u T
    rw [slab_zero] at hk
    dsimp only at hk
    -- the centred score is d times the physical one
    have hc1 := centred_eq X hT0 u (ν * X.α) ω
    have ha : -(z * Dv) ≤ affineScore X.law X.N X.B (u / X.d) (ν * X.α) 0 0 (X.physical T) ω :=
      not_lt.1 n2
    have hwc := winner_centred X hT0 (u := u) (S := X.score 0 T u 0 ω) (k := k) (x := wstart X u T ω)
      (by rw [hS]; push_cast; ring)
    have hcen : (X.score 0 T u 0 ω - T * X.speed u) / X.d =
        affineScore X.law X.N X.B (u / X.d) (ν * X.α) 0 0 (X.physical T) ω := by
      rw [hc1]; field_simp
    have hn1 : ¬ z * Dv < (k : ℝ) + u / X.d * ((wstart X u T ω : ℝ) - ((0 : ℤ) : ℝ)) -
        ((X.physical T : ℝ) - ((0 : ℝ≥0) : ℝ)) * velocity X.law X.N (marks ∘ X.B) (u / X.d) +
        h / X.d / 2 * |(wstart X u T ω : ℝ) - ((0 : ℤ) : ℝ) - ν * X.α *
          ((X.physical T : ℝ) - ((0 : ℝ≥0) : ℝ))| := fun hlt =>
      n1 ⟨0, wstart X u T ω, 0, k, zero_le, by simp, by simp; linarith, hk, hlt⟩
    simp only [Int.cast_zero, NNReal.coe_zero, sub_zero] at hn1 hwc
    rw [hwc, hcen, physical_coe X hT0] at hn1
    have hνT : ν * X.α * (T / X.α) = T * ν := by field_simp
    rw [hνT] at hn1
    push Not at hn1
    apply hω
    set a := affineScore X.law X.N X.B (u / X.d) (ν * X.α) 0 0 (X.physical T) ω
    have hzD : 0 ≤ z * Dv := by positivity
    have habs : |(wstart X u T ω : ℝ) - T * ν| ≤ 4 * X.d / h * z * Dv := by
      have h3 : h / X.d / 2 * |(wstart X u T ω : ℝ) - T * ν| ≤ 2 * (z * Dv) := by linarith
      have h4 : |(wstart X u T ω : ℝ) - T * ν| = (2 * X.d / h) * (h / X.d / 2 *
          |(wstart X u T ω : ℝ) - T * ν|) := by field_simp
      rw [h4]
      calc 2 * X.d / h * (h / X.d / 2 * |(wstart X u T ω : ℝ) - T * ν|)
          ≤ 2 * X.d / h * (2 * (z * Dv)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 * X.d / h * z * Dv := by ring
    constructor
    · have hSd : X.score 0 T u 0 ω - T * X.speed u = X.d * a := hc1
      rw [hSd]
      have : -(X.d * a) ≤ X.d * (z * Dv) := by nlinarith
      nlinarith [mul_le_of_le_one_left hzD hd1, show 0 ≤ 4 * X.d / h * z * Dv by positivity]
    · nlinarith [show 0 ≤ z * Dv by positivity]
  calc X.law.real _ ≤ X.law.real (E1 ∪ E2 ∪ N0) := measureReal_mono hsub
    _ ≤ X.law.real E1 + X.law.real E2 + X.law.real N0 :=
        (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    _ ≤ 2 * C * Real.exp (-(c * z)) := by rw [hN0]; linarith

end Rays.Ends

end TetrominoDeposition.Speed
