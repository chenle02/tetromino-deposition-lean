/-
Le Chen. The physical first-interval coupling for an arbitrary starting law. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {data : LocalData Ω} {θ : unitInterval} {μ : Gaussian.Law} [IsProbabilityMeasure μ]
  {τ : ℕ → Gaussian.Law} {d e : ℝ}

/-- Fix the error power before the age, sites and samples. Only the first
moment of each loss is used. The extra d + 2 pays for summing over sites. -/
lemma coupling (hc : MarkedClocks θ P data.N data.A)
    (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n ∧ data.B n ≤ (n : ℝ))
    (hx : ∀ j : ℤ, Integrable (fun X => X j) μ) (hl : LocalBounds P data μ)
    (ht : ∀ n, (P.prod μ).map (pinnedHeight data n) = τ n)
    (hd : 0 < d) (he : 0 < e) :
    Offers.First data.B d e (fun n => P.map (rows data n)) μ τ := by
  obtain ⟨_, _, hg⟩ := hl.1 1 le_rfl
  obtain ⟨C, hC, hh⟩ := hl.2.2 1 d 1 (e + d + 2) zero_lt_one hd le_rfl (by positivity)
  refine ⟨6 * C, by positivity, ?_⟩
  filter_upwards [hb, hg, hh, eventually_ge_atTop 1] with n hb hg hh hn
  have hs : (n : Time) ≤ 2 * (n : Time) := by rw [two_mul]; exact le_add_self
  have h (j : ℤ) : Moment (P.prod μ) (lost data d n j) 1 C ((n : ℝ) ^ (-(e + d + 2))) :=
    (hh n hs j ((n : ℝ) ^ d) (by rw [one_mul]) .start).2
  obtain ⟨ha, hu⟩ := marginals μ hc n
  obtain ⟨hi, hcost⟩ := cost_estimate hc h
  refine ⟨sites_ae hc d n, ?_, (P.prod μ).map (sample data n),
    (Measure.isProbabilityMeasure_map_iff (sample_meas hc n).aemeasurable).mpr inferInstance,
    ha, hu.trans (ht n), hi, hcost.trans (rate (by exact_mod_cast hn) hd hb.1 hb.2 hC)⟩
  exact fun j hj => best_integrable hc hj (hx j) (Separation.moment_one (hg n hs j)) (h j)

end TetrominoDeposition.Endgame.Triple.FirstInterval
