/-
Le Chen. Restore the units of the three normalized coordinates. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleRestrictionCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple

lemma RapidLosses.unit {ω : ℕ → Measure (Middle → ℝ)} {ω' : ℕ → Measure (Fresh → ℝ)}
    (h : RapidLosses ω ω') : Losses ω ω' := by
  have hu : Below (fun n => (n : ℝ) ^ (-(1 : ℝ))) (fun _ => 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
      (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)).trans (by norm_num)⟩
  obtain ⟨h₁, h₂⟩ := h 1 zero_lt_one
  exact ⟨(h₁.growth hu).2, (h₂.growth hu).2⟩

variable {Ω : Type} [MeasurableSpace Ω] {g l x y : Ω → ℝ}

/-- One scale factor from the gain, two from the squared difference. -/
lemma restore_covariance (ν : Measure Ω) {B : ℝ} (hB : 0 < B)
    (hg : Measurable g) (hx : Measurable x) (hy : Measurable y) :
    B ^ 3 * Three.cov (ν.map (fun w => ![g w / B, x w / B, y w / B])) =
      covariance g (fun w => (x w - y w) ^ 2) ν := by
  have hm : Measurable (fun w => ![g w / B, x w / B, y w / B]) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact hg.div_const B
    · exact hx.div_const B
    · exact hy.div_const B
  have h₀ : Measurable (fun u : Three.Point => u 0) := measurable_pi_apply 0
  have h₁ : Measurable (fun u : Three.Point => (u 1 - u 2) ^ 2) :=
    ((measurable_pi_apply 1).sub (measurable_pi_apply 2)).pow_const (2 : ℕ)
  rw [Three.cov, covariance_map_fun h₀.aestronglyMeasurable h₁.aestronglyMeasurable
    hm.aemeasurable]
  change B ^ 3 * covariance (fun w => g w / B) (fun w => (x w / B - y w / B) ^ 2) ν = _
  simp_rw [← sub_div, div_pow]
  rw [covariance_fun_div_left, covariance_fun_div_right]
  field_simp

/-- A restricted triple comes from the same two endpoints and the full
gain minus its loss. The unrestricted covariance may live on the sample
space before the raw observations were read. -/
lemma restriction_of_growth {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {b U : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (hs : Doubling.Scale b)
    (hn : ∀ᶠ n : ℕ in atTop, b n ≤ (n : ℝ))
    (hg : Growth μ (size b ε) g) (hx : Growth μ (size b ε) x)
    (hy : Growth μ (size b ε) y)
    (hl : ∀ L : ℝ, 0 < L → Growth μ (fun n => (n : ℝ) ^ (-L)) l)
    (hu : ∀ n, covariance g (fun w => (x w - y w) ^ 2) (μ n) = U n) :
    Doubling.Restriction b (fun n => (μ n).map
      (fun w => ![(g w - l w) / b n, x w / b n, y w / b n])) U := by
  intro M hM
  obtain ⟨C, hC, hc⟩ := loss_error he hs hn hg (hx.sub hy) hl M hM
  obtain ⟨_, _, hb⟩ := hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, hb] with n h hbn
  rw [← hu n, restore_covariance (g := fun w => g w - l w) (μ n)
    (zero_lt_one.trans_le hbn.1) (hg.1.sub (hl 1 zero_lt_one).1) hx.1 hy.1]
  exact h

end TetrominoDeposition.Endgame.Triple
