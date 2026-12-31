/-
Le Chen. Two endpoint errors in the same stationary coupling. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PeakLimit
public import TetrominoDeposition.Ring.Response
public import TetrominoDeposition.Ring.CountRelaxation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {π : Measure (Surface L)}

lemma flat_error {w : List (Letter L)} (hw : Fits w) (f : Surface L) :
    (run w 0 0 - (peak (run w f) - peak f))^2 ≤
      4 * (halfRange f ^ 2 + halfRange (run w f) ^ 2) := by
  have h₁ := run_compare hw f 0 (peak f) (fun x => by simpa using le_peak f x) 0
  have h₂ := run_compare hw 0 f (-low f) (fun x => by
    simpa only [Pi.zero_apply,← sub_eq_add_neg] using sub_nonneg.mpr (low_le f x)) 0
  have h₃ := low_le (run w f) 0
  have h₄ := le_peak (run w f) 0
  rcases le_total (run w 0 0) (peak (run w f) - peak f) with hh|hh
  · rw [sub_sq_comm]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hh)
      (show peak (run w f) - peak f - run w 0 0 ≤ 2 * halfRange (run w f) by
        unfold halfRange; linarith) 2).trans ?_
    nlinarith [sq_nonneg (halfRange f)]
  · refine (pow_le_pow_left₀ (sub_nonneg.mpr hh)
      (show run w 0 0 - (peak (run w f) - peak f) ≤ 2 * halfRange f by
        unfold halfRange; linarith) 2).trans ?_
    nlinarith [sq_nonneg (halfRange (run w f))]

def flatSite (n : ℕ) (p : Surface L × Stream L) := height p.2 n 0

lemma flatSite_l2 (ha : Admissible L μ) (π : Measure (Surface L)) [IsProbabilityMeasure π]
    (n : ℕ) : MemLp (flatSite n) 2 (π.prod (streamLaw L μ)) :=
  measurePreserving_snd.hasLaw.memLp_comp (height_columns ha (stream_iid L μ) n 0)

lemma endpoint_mean_square (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    [IsProbabilityMeasure π] (hs : Stationary μ π) (n : ℕ) :
    (∫ p, (flatSite n p - peakSum n p)^2 ∂π.prod (streamLaw L μ)) ≤ 8 * rangeBound L μ := by
  let R := fun f : Surface L => halfRange f ^ 2
  let Q := π.prod (streamLaw L μ)
  obtain ⟨_,hi,_,hb⟩ := stationary_spread ha hp hs
  have ir : Integrable R π := hi
  have h₁ : HasLaw Prod.fst π Q := measurePreserving_fst.hasLaw
  have h₂ : HasLaw (evolve n) π Q := ⟨(evolve_meas n).aemeasurable,hs.count ha n⟩
  have h₃ : MemLp (peakSum n) 2 Q := sum_columns_l2 (delta_l2 ha π) n
  have ih := ((flatSite_l2 ha π n).sub h₃).integrable_sq
  have i₁ := h₁.integrable_comp ir
  have i₂ := h₂.integrable_comp ir
  refine (integral_mono_ae ih ((i₁.add i₂).const_mul 4) ?_).trans ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      ((stream_iid L μ).fits_ae ha)] with p hw
    change (flatSite n p - peakSum n p)^2 ≤ 4 * (R p.1 + R (evolve n p))
    rw [peakSum_eq p n (hw n),evolve]
    simp only [R,halfRange_relative]
    exact flat_error (hw n) p.1
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add i₁ i₂,h₁.integral_comp ir.aestronglyMeasurable,
      h₂.integral_comp ir.aestronglyMeasurable]
    change (∫ f, R f ∂π) ≤ rangeBound L μ at hb
    linarith

end TetrominoDeposition.Ring
