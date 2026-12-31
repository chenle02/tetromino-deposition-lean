/-
Le Chen. Identify the marginal and the four costs in Triple.Cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalGains

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row : ℕ → Ω → Offers.Row} {M : ℕ → Measure MiddleSample}
  {Λ : ℕ → Measure FarSample} {ε : ℝ}

/-- The same row and walk are used in both images, including the start loss
in the seventh middle coordinate. Retain the inner increment jointly. -/
lemma ends_law {n r : ℕ} {a : Ω → Offers.Row} {σ : Measure MiddleSample}
    {τ : Measure FarSample}
    (hm : HasLaw (localMiddle data a n) σ (P.prod ν))
    (hf : HasLaw (localFar data a n r) τ (P.prod ν)) :
    τ.map (fun s => (s.1, s.2.1)) = σ.map (readEnds r) := by
  rw [← hf.map_eq, ← hm.map_eq,
    AEMeasurable.map_map_of_aemeasurable
      (measurable_fst.prodMk measurable_snd.fst).aemeasurable hf.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (measurable_readEnds r).aemeasurable hm.aemeasurable]
  rfl

/-- Project the losses from the same extended sample on which the joint
marginal was identified. Every requested rate is in physical units. -/
lemma cuts (he : 0 < ε) (hb : ∀ᶠ n : ℕ in atTop, 1 ≤ data.B n)
    (hl : LocalBounds P data ν)
    (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν))
    (hf : ∀ᶠ n : ℕ in atTop, HasLaw (localFar data (row n) n (Doubling.radius data.B ε n))
      (Λ n) (P.prod ν)) : Cuts (Doubling.radius data.B ε) M Λ := by
  refine ⟨(hm.and hf).mono fun _ h => ends_law h.1 h.2, ?_⟩
  intro L hL i
  refine at_scale (ρ := P.prod ν) (y := fun n w => pathLoss data n (Doubling.radius data.B ε n) w i) ?_ ?_
  · exact hf.mono fun _ hn => coordinate_map hn measurable_snd.snd i
  · intro q hq
    obtain ⟨C, hC, hc⟩ := path_moments he hb hl hq hL
    exact ⟨C, hC, hc.mono fun _ hn => hn i⟩

end TetrominoDeposition.Endgame.Triple.Physical
