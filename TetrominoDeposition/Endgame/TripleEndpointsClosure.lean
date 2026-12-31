/-
Le Chen. Recover both walk marginals from the split and all four endpoint moments. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleEndpointsMoments
public import TetrominoDeposition.Endgame.TripleAssemblyIdentification

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Triple

namespace Triple.Endpoint

lemma coordinate {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Gaussian.Law}
    {π : Ω → Profile ℝ} {read : Ω → ι → ℝ} {i : ι} {j : ℤ} {v : ℝ≥0}
    (hp : Measurable π) (hr : Measurable read) (h : μ.map π = ν)
    (hj : HasLaw (fun X : Profile ℝ => X j) (gaussianReal 0 v) ν)
    (he : ∀ s, read s i = π s j) :
    HasLaw (fun x => x i) (gaussianReal 0 v) (μ.map read) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) hr, ← hj.map_eq, ← h,
    Measure.map_map (measurable_pi_apply j) hp]
  exact congrArg (fun f => μ.map f) (funext he)

/-- The fresh marginal follows by projecting the joint law of the row and walk. -/
lemma marginals {M : Measure MiddleSample} {F : Measure FreshSample}
    {ρ : Measure Offers.Row} [IsProbabilityMeasure ρ] {μ ν : Gaussian.Law}
    [IsProbabilityMeasure ν] (h : Split M F ρ μ ν) :
    M.map (fun s => s.2.1) = ν ∧ F.map (fun s => s.2.1) = ν := by
  refine ⟨h.1, ?_⟩
  calc
    F.map (fun s => s.2.1) = (F.map (fun s => (s.1, s.2.1))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk measurable_snd.fst)]
      rfl
    _ = ν := by rw [h.2.2, Measure.map_snd_prod, measure_univ, one_smul]

end Triple.Endpoint

open Triple.Endpoint

/-- The same eventual pair of walk marginals supplies the endpoint estimates
for the assembly and for both covariance comparisons. -/
theorem tripleEndpoints : TripleEndpoints := by
  intro D r ν _ M _ F _ ω ω' hw hm
  refine ⟨at_scale (D := D) ?_, at_scale (D := D) ?_, at_scale (D := D) ?_,
    at_scale (D := D) ?_⟩
  · filter_upwards [hm] with n hn
    exact coordinate measurable_snd.fst (measurable_readMiddle (r n)) hn.1
      (both hw (r n)).1 (fun _ => rfl)
  · filter_upwards [hm] with n hn
    exact coordinate measurable_snd.fst (measurable_readMiddle (r n)) hn.1
      (both hw (r n)).2 (fun _ => rfl)
  · filter_upwards [hm] with n hn
    exact coordinate measurable_snd.fst (measurable_readFresh (r n)) hn.2
      (both hw (r n)).1 (fun _ => rfl)
  · filter_upwards [hm] with n hn
    exact coordinate measurable_snd.fst (measurable_readFresh (r n)) hn.2
      (both hw (r n)).2 (fun _ => rfl)

end TetrominoDeposition.Endgame
