/-
Le Chen. T:sh-order, I15b. The two factors on a single clock sample. Book, Chapter 20.
Adapted from Sh/AnchorMixedTransfer/Compare.lean (SQ2 M2).
-/
module

public import TetrominoDeposition.Sh.UprightMixedProofMoments
public import TetrominoDeposition.Sh.UprightMixedProofRates
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Sizes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.UprightTransfer

open Graphical Ages Gaussian.Transfer

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {σ : Gaussian.Law} {b : ℝ → ℝ} {m : ℕ}

/-- I15a uses the score reader. The common run uses the same flat profile
on the full-measure event where all incoming scores are realized. -/
lemma flat_integral (hN : Clocks P N) (t : Time) (a : Test m) :
    (∫ ω, a.prod (flatField N t ω) ∂P) =
      ∫ ω, a.prod (fun i => Upright.field N t 0 i ω) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [(depth_and_good hN).2] with ω hn
  exact congrArg a.prod (funext fun i => (flat_score hn t i).symm)

/-- Use cutoff √m m^δ on the two oscillations. Both factors on the
left are read on the repinned evolution of the *same* initial sample. -/
lemma compare_test {K L c A s₀ δ E : ℝ}
    (hN : Clocks P N) (hs : Upright.Equilibrium.Attains.{u} 0 σ)
    (hcommon : Upright.Tilts.CommonPast.{u} 0 σ)
    (bond : ∀ N' : Ω → Counts, Clocks P N' → Origin P N' σ b A s₀)
    (t : Time) (ht : s₀ ≤ (t : ℝ)) (hm : 1 ≤ m)
    (hK : 0 < K) (hL : 0 < L) (hc : 0 < c) (hA : 0 < A) (hd : 0 < δ)
    (hscale : c * Real.sqrt m * ((m : ℝ)^δ)^2 ≤ b t)
    (h4 : Fourth σ id m K) (hf : Fourth P (flatField N t) m L)
    (a : Test m) (hflat : |∫ ω, a.prod (fun i => Upright.field N t 0 i ω) ∂P| ≤
      E * (m / (m : ℝ)^δ)) :
    |∫ Y, a.prod Y ∂σ| ≤ (2*A/c + 4*(K+L) + E) * (m : ℝ)^(1-δ) := by
  let _ := hs.1
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hx := Real.one_le_rpow hm' hd.le
  have hy := hs.2.2.2.2.2 Ω P N hN t
  have snd : HasLaw Prod.snd P (σ.prod P) := measurePreserving_snd.hasLaw
  have he : |(∫ Y, a.prod Y ∂σ) - (∫ ω, a.prod (flatField N t ω) ∂P)| ≤
      (2*A/c + 4*(K+L)) * (m / (m : ℝ)^δ) := by
    rw [← hy.integral_comp (f := a.prod) (a.integrable h4).aestronglyMeasurable,
      ← snd.integral_comp (a.integrable hf).aestronglyMeasurable]
    exact (a.compare (h4.pull hy) (hf.pull snd) (all_bonds hN hs hcommon bond t ht)
      (show 0 < Real.sqrt m * (m : ℝ)^δ by positivity)).trans
        (cutoff_cost hm0 hx hc hA hK hL hscale)
  rw [flat_integral hN t a] at he
  rw [add_mul, Real.rpow_sub hm0, Real.rpow_one]
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add he hflat)

end TetrominoDeposition.Sh.UprightTransfer
