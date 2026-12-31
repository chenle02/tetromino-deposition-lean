/-
Le Chen. Roughness at all distances on the given physical law. Book, Chapter 15
(E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsLower

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace StationaryMoments

/-- Distance one follows from the bound at distance two by the stationary shift. -/
lemma distance_two {σ : Measure (Profile ℝ)}
    (hshift : ∀ i : ℤ, ProbabilityTheory.HasLaw (fun Y => Ages.repin (shift i Y)) σ σ)
    (hi : ∀ i : ℤ, Integrable (fun Y => Y i) σ) :
    (∫ Y, |Y 2| ∂σ) ≤ 2 * ∫ Y, |Y 1| ∂σ := by
  have he := (hshift 1).integral_comp (f := fun Y => |Y 1|) (hi 1).abs.aestronglyMeasurable
  change (∫ Y, |Y (1 + 1) - Y (0 + 1)| ∂σ) = _ at he
  norm_num at he
  have h := integral_mono (hi 2).abs (((hi 2).sub (hi 1)).abs.add (hi 1).abs)
    (fun Y => show |Y 2| ≤ |Y 2 - Y 1| + |Y 1| by
      simpa only [sub_add_cancel] using abs_add_le (Y 2 - Y 1) (Y 1))
  change (∫ Y, |Y 2| ∂σ) ≤ ∫ Y, |Y 2 - Y 1| + |Y 1| ∂σ at h
  have hd : Integrable (fun Y => |Y 2 - Y 1|) σ := ((hi 2).sub (hi 1)).abs
  rw [integral_add hd (hi 1).abs, he, ← two_mul] at h
  exact h

lemma lower {Ω : Type*} [MeasurableSpace Ω] {X : Ages.Diagram Ω}
    {ν : Measure (Profile ℝ)} {K : ℕ → ℝ} (hl : X.FlatLimit ν)
    (hs : StationaryPhysical X ν) (hf : flat X K) (hlo : FlatIncrementLower X) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt n ≤ ∫ Y, |Y n| ∂physicalLaw X ν := by
  obtain ⟨L, c, hL, hc, h⟩ := flat_lower hf hlo
  have hi := fun i => (hs.2.2.2.1 i).1
  have hlarge (n : ℕ) (hn : 2 ≤ n) :
      c * Real.sqrt n ≤ ∫ Y, |Y n| ∂physicalLaw X ν := by
    let a := L * Real.sqrt n
    have ha : 0 ≤ a := by unfold a; positivity
    have hg : Continuous (fun x : ℝ => min |x| a) := continuous_abs.min continuous_const
    have hb : ∀ x : ℝ, |min |x| a| ≤ a := fun x => by
      rw [abs_of_nonneg (le_min (abs_nonneg _) ha)]
      exact min_le_right _ _
    refine (test_ge hl n 0 hg hb (h n hn)).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun Y => le_min (abs_nonneg _) ha)
      (hi n).abs ?_
    filter_upwards [hs.2.1] with Y hY
    simp [hY]
  refine ⟨c/2, by positivity, fun n hn => ?_⟩
  by_cases h₂ : 2 ≤ n
  · exact (mul_le_mul_of_nonneg_right (by linarith : c/2 ≤ c)
      (Real.sqrt_nonneg _)).trans (hlarge n h₂)
  have htwo := (hlarge 2 le_rfl).trans (distance_two hs.2.2.1 hi)
  have he : (1 : ℝ) ≤ Real.sqrt (2 : ℕ) := by
    simp
  rw [show n = 1 by omega, Nat.cast_one, Real.sqrt_one]
  norm_num only [Nat.cast_ofNat] at htwo he
  linarith [mul_le_mul_of_nonneg_left he hc.le]

end StationaryMoments

open StationaryMoments

universe u

/-- The upper moment estimates, and the lower bound conditional on the
fixed-distance estimate for flat data, all on the same physical law. -/
theorem stationaryMomentsSupply : StationaryMomentsSupply.{u} := by
  intro Ω _ X ν hl hs hf σ
  obtain ⟨K, hK⟩ := hf
  have h : StationaryMoments.flat X K := hK Ω X.law X.N X.B X.clocks
  have hu := upper hl hs h
  let : IsProbabilityMeasure (physicalLaw X ν) := hs.1
  exact ⟨⟨K, hu⟩, second hs.2.1 hu, lower hl hs h⟩

end TetrominoDeposition.Cell
