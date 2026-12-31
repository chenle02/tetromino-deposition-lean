/-
Le Chen. Motion test: the spatial test of the profile r units back, read in
the boxes of the motion test. One use of the spatial input covers all sites within 24 r; its
scale e has radius at most 25 2^e r and ends at the age t - r, so it lies in the motion box e.
-/
module

public import TetrominoDeposition.Mix.LocalMotion.Read
public import TetrominoDeposition.Mix.LocalMotion.Cover
public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Mix.LocalMotion

open Graphical (Counts Time good)
open Cell (search_event)
open Ages (Diagram)

universe v

/-- The sticky clocks are good and the noise is cadlag, almost surely. -/
lemma clean_all {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    ∀ᵐ ω ∂X.law, good (eClocks X ω) ∧ ∀ i, IsCadlag (sNoise X ω i) := by
  obtain ⟨hl, -⟩ := Bridge.stickyBridge S X
  filter_upwards [search_event hl.clocks, hl.cadlag] with ω h hc
  exact ⟨h.1, hc⟩

theorem spatial_boxes (hs : UniformSpatialSlope.{v}) : ∃ p : ℝ, 0 < p ∧
    ∀ om : ℝ, 0 < om → om < 1 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ α : unitInterval, 0 < (α : ℝ) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (t r : Time) (y : ℤ), 1 ≤ (r : ℝ) → r ≤ t →
          let Rd : ℕ → ℝ := fun e => 26 * (2 ^ e * (r : ℝ))
          ∃ F : (e : ℕ) → Set (closeSites y (Rd e) → Time → ℕ × ℝ), (∀ e, MeasurableSet (F e)) ∧
            ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α →
              let box : (e : ℕ) → Set S := fun e =>
                {ω | boxInput (eClocks X) (sNoise X) (closeSites y (Rd e))
                  (t - (Rd e).toNNReal) t ω ∈ F e}
              (∀ᵐ ω ∂X.law, (∃ z : ℤ, |(z : ℝ) - y| ≤ 24 * r ∧
                ε * r < |X.score 0 (↑(t - r)) 0 z ω - X.score 0 (↑(t - r)) 0 y ω|) →
                  ∃ e, ω ∈ box e) ∧
              ∀ e, X.law.real (box e) ≤
                C * Real.exp (-(c * ε ^ p * (2 ^ e * (r : ℝ)) ^ (1 - om))) := by
  obtain ⟨p, hp, H⟩ := hs
  refine ⟨p, hp, fun om h0 h1 => ?_⟩
  obtain ⟨C, c, hC, hc, G⟩ := H om h0 h1
  refine ⟨C, c * (1 / 48) ^ p, hC, by positivity, ?_⟩
  intro α hα ε hε hε1 t r y hr hrt Rd
  have hr0 : (0 : ℝ) < r := zero_lt_one.trans_le hr
  let m := ⌊24 * (r : ℝ)⌋₊
  have hm : (m : ℝ) ≤ 24 * r := Nat.floor_le (by positivity)
  have hm' : 24 * (r : ℝ) < m + 1 := Nat.lt_floor_add_one _
  have hm1 : 1 ≤ m := Nat.le_floor (by push_cast; linarith)
  have hx : 0 ≤ ε * r / 2 := by positivity
  have hx1 : ε * r ≤ r := mul_le_of_le_one_left hr0.le hε1
  obtain ⟨F, hF, K⟩ := G α hα (ε / 48) (by positivity) (by linarith) (t - r) y m hm1
    (ε * r / 2) hx
  let R : ℕ → ℝ := fun e => 2 ^ e * ((m : ℝ) + ε * r / 2)
  have hR (e : ℕ) : R e + r ≤ Rd e := by
    have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h3 : R e ≤ 2 ^ e * (25 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (r : ℝ) ≤ 2 ^ e * r := le_mul_of_one_le_left hr0.le h2
    change R e + r ≤ 26 * (2 ^ e * (r : ℝ))
    nlinarith
  have hR0 (e : ℕ) : 0 ≤ R e := by positivity
  have sub (e : ℕ) : closeSites y (R e) ⊆ closeSites y (Rd e) := fun z hz =>
    le_trans (show |(z : ℝ) - y| ≤ R e from hz) (by linarith [hR e])
  have time (e : ℕ) : t - (Rd e).toNNReal ≤ t - r - (R e).toNNReal := by
    rw [tsub_tsub]
    refine tsub_le_tsub_left ?_ t
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (hR0 e),
      Real.coe_toNNReal _ (by linarith [hR0 e, hR e])]
    linarith [hR e]
  refine ⟨fun e => restrict (sub e) (t - r - (R e).toNNReal) (t - r) ⁻¹' F e,
    fun e => restrict_measurable _ _ _ (hF e), ?_⟩
  intro S _ X hX box
  obtain ⟨K1, K2⟩ := K S X hX
  have same : ∀ᵐ ω ∂X.law, ∀ e, ω ∈ box e ↔
      boxInput (eClocks X) (sNoise X) (closeSites y (R e)) (t - r - (R e).toNNReal) (t - r) ω ∈
        F e := by
    filter_upwards [clean_all X] with ω hω e
    change restrict _ _ _ _ ∈ F e ↔ _
    rw [restrict_box (sub e) (fun z => (hω.1.1 z).2.1) (time e) tsub_le_self tsub_le_self]
  constructor
  · filter_upwards [same, K1] with ω hs hk
    rintro ⟨z, hz, hq⟩
    have near : |z - y| ≤ (m : ℤ) := by
      have e : (((z - y).natAbs : ℕ) : ℝ) ≤ 24 * r := by
        rw [Nat.cast_natAbs]; push_cast; exact hz
      have := Nat.le_floor e
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    have low : ε / 48 * (m : ℝ) + ε * r / 2 ≤ ε * r := by
      nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε / 48)]
    obtain ⟨e, he⟩ := hk ⟨z, near, low.trans_lt hq⟩
    exact ⟨e, (hs e).mpr he⟩
  · intro e
    have e1 : X.law.real (box e) = X.law.real {ω | boxInput (eClocks X) (sNoise X)
        (closeSites y (R e)) (t - r - (R e).toNNReal) (t - r) ω ∈ F e} := by
      refine measureReal_congr ?_
      filter_upwards [same] with ω hs
      exact hs e
    rw [e1]
    refine (K2 e).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC.le)
    have e2 : (ε / 48) ^ p = (1 / 48) ^ p * ε ^ p := by
      rw [← Real.mul_rpow (by norm_num) hε.le]; congr 1; ring
    have e3 : (2 ^ e * (r : ℝ)) ^ (1 - om) ≤ (R e) ^ (1 - om) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    change c * (1 / 48) ^ p * ε ^ p * _ ≤ c * (ε / 48) ^ p * (R e) ^ (1 - om)
    rw [e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left e3 (by positivity)

end TetrominoDeposition.Mix.LocalMotion
