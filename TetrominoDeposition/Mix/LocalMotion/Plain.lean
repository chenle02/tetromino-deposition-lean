/-
Le Chen. Motion test: the plain first-power bound of L:mix-a12, from the
plain spatial bound and the upper bound of the speed gap. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Cover
public import TetrominoDeposition.Mix.LocalMotion.Depth
public import TetrominoDeposition.Mix.LocalMotion.Straight
public import TetrominoDeposition.Mix.LocalMotion.Profile
public import TetrominoDeposition.Mix.LocalMotion.Absorb

@[expose] public section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Time)
open Ages (Diagram)

universe v

/-- The cost of the bad events, with one power of ε. -/
theorem fails_tail (hs : UniformSpatialPlain.{v}) : ∃ K A c p : ℝ, 0 < K ∧ 0 < A ∧ 0 < c ∧
    0 < p ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t r : Time) (y : ℤ) (h ε : ℝ),
      1 ≤ (r : ℝ) → 0 < h → h ≤ 1 → 0 < ε → ε ≤ 1 →
        X.law.real {ω | Fails X h ε t r y ω} ≤
          K * (2 + (r : ℝ)) ^ A * Real.exp (-(c * ε ^ p * r)) := by
  obtain ⟨A, c, hA, hc, H⟩ := straight_tail.{v}
  obtain ⟨C, c', p, hC, hc', hp, G⟩ := profile_tail hs
  let k := min c (min c' 12)
  have hk : 0 < k := lt_min hc (lt_min hc' (by norm_num))
  refine ⟨9 + C, A, k, p + 2, by positivity, by linarith, hk, by positivity, ?_⟩
  intro S _ X t r y h ε hr hh hh1 hε hε1
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  have ha : (0 : ℝ) ≤ (t - r : Time) := NNReal.coe_nonneg _
  let P := (2 + (r : ℝ)) ^ A
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) (by linarith)
  let E := Real.exp (-(k * ε ^ (p + 2) * r))
  have hE : 0 < E := Real.exp_pos _
  -- every single cost is at most a constant times P E
  have cost {a b : ℝ} (hab : k ≤ a) (hb : ε ^ (p + 2) ≤ b) : Real.exp (-(a * b * r)) ≤ E := by
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ hr0.le))
    exact mul_le_mul hab hb (Real.rpow_nonneg hε.le _) (hk.le.trans hab)
  have e2 : ε ^ (p + 2) ≤ ε ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have e1 : ε ^ (p + 2) ≤ ε ^ (p + 1) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have e0 : ε ^ (p + 2) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  let B : ℝ → Set S := fun u => {ω | ε * r < |X.score (↑(t - r)) r u y ω - r * X.speed u|}
  have hB (u : ℝ) (hu : |u| ≤ 1) : X.law.real (B u) ≤ 2 * P * E := by
    refine (H S X u hu _ r ε ha hr hε hε1 y).trans ?_
    exact mul_le_mul_of_nonneg_left (cost (min_le_left _ _) e2) (by positivity)
  have c0 : Real.exp (-(12 * (r : ℝ))) ≤ E := by
    have hk12 : k ≤ 12 := (min_le_right _ _).trans (min_le_right _ _)
    have := cost hk12 e0
    rwa [mul_one] at this
  have hD := (depth_tail X ha hr y).trans
    (mul_le_mul_of_nonneg_left c0 (by norm_num : (0 : ℝ) ≤ 3))
  have hG := (G S X (t - r) r ε hr hε hε1 y).trans (mul_le_mul_of_nonneg_left
    (cost ((min_le_right _ _).trans (min_le_left _ _)) e1) hC.le)
  have habs : |h| ≤ 1 := by rwa [abs_of_pos hh]
  have h0 := hB 0 (by simp)
  have h1 := hB h habs
  have h2 := hB (-h) (by rwa [abs_neg])
  have sub : {ω | Fails X h ε t r y ω} ⊆ ((B 0 ∪ B h) ∪ B (-h)) ∪
      ({ω | ∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|} ∪
        {ω | ∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
          ε * r < |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω|}) := by
    rintro ω (⟨u, hu, hq⟩ | hq | hq)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hq))
      · exact Or.inl (Or.inl (Or.inr hq))
      · exact Or.inl (Or.inr hq)
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hq)
  have u1 := measureReal_mono (μ := X.law) sub (measure_ne_top _ _)
  have u2 := measureReal_union_le (μ := X.law) ((B 0 ∪ B h) ∪ B (-h))
    ({ω | ∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|} ∪
        {ω | ∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
          ε * r < |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω|})
  have u3 := measureReal_union_le (μ := X.law) (B 0 ∪ B h) (B (-h))
  have u4 := measureReal_union_le (μ := X.law) (B 0) (B h)
  have u5 := measureReal_union_le (μ := X.law)
    {ω | ∃ x q, X.HasScore (↑(t - r)) r 0 x y ω q ∧ 24 * (r : ℝ) < |(x : ℝ) - y|}
    {ω | ∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
      ε * r < |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω|}
  have hPE : E ≤ P * E := le_mul_of_one_le_left hE.le hP
  have hCE := mul_le_mul_of_nonneg_left hPE hC.le
  change _ ≤ (9 + C) * P * E
  have e : (9 + C) * P * E = 3 * (2 * P * E) + 3 * (P * E) + C * (P * E) := by ring
  rw [e]
  linarith

/-- **The plain motion bound of L:mix-a12.** -/
theorem motionPlain_of (hU : UniformSpeedUpper.{v}) (hs : UniformSpatialPlain.{v}) :
    UniformMotionPlain.{v} := by
  obtain ⟨m, a, hm, hm1, ha, hslope⟩ := slope_choice hU
  obtain ⟨K, A, c, p, hK, hA, hc, hp, H⟩ := fails_tail hs
  have hq : 0 < (1 + a) * p := by positivity
  let c₁ := c * (m / 100) ^ p
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  obtain ⟨C, hC, hab⟩ := absorb hA hc₁ hq hK
  refine ⟨2 * ((1 + a) * p), C, c₁, by positivity, hC, hc₁, ?_⟩
  intro α _ δ hδ hδ1 t r y hr hrt S _ X _
  obtain ⟨hh, hh1, hK'⟩ := hslope δ hδ hδ1
  let h := m * δ ^ a
  let ε := δ * h / 100
  have hε : 0 < ε := by unfold ε; positivity
  have hε1 : ε ≤ 1 := by
    have : δ * h ≤ 1 := (mul_le_of_le_one_left hh.le hδ1).trans hh1
    unfold ε; linarith
  have he : ε ^ p = (m / 100) ^ p * δ ^ ((1 + a) * p) := by
    have : ε = m / 100 * δ ^ (1 + a) := by
      unfold ε h; rw [Real.rpow_add hδ, Real.rpow_one]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
  have even : X.speed (-h) = X.speed h := by
    obtain ⟨_, _, h⟩ := uniformScore.{v} 0 le_rfl
    exact ((h S X).2.2.2.2.1 _).1
  refine hab δ r _ hδ hδ1 hr measureReal_le_one ?_
  have cover : ∀ᵐ ω ∂X.law, (∃ p ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) (t - r) t y,
      p.2.2 + X.score 0 (↑(t - r)) 0 p.2.1 ω = X.score 0 (t : ℝ) 0 y ω ∧
        (δ * (r : ℝ) < |(p.2.1 : ℝ) - (y : ℝ)| ∨
          δ * (r : ℝ) < |p.2.2 - (r : ℝ) * X.speed 0|)) → Fails X h ε t r y ω := by
    filter_upwards [fine_all X] with ω hω
    rintro ⟨q, hq, hw, hb⟩
    by_contra hf
    have := steady_or_fails X hrt y hω hδ hh hh1 (hK' S X) even hf q hq hw
    rcases hb with hb | hb
    · exact absurd this.1 (not_le.mpr hb)
    · exact absurd this.2 (not_le.mpr hb)
  have last := H S X t r y h ε hr hh hh1 hε hε1
  rw [he, ← mul_assoc] at last
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) last
  filter_upwards [cover] with ω hω using hω

end TetrominoDeposition.Mix.LocalMotion
