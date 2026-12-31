/-
Le Chen. The first interval for the stationary and the Gaussian start. Book, Chapter 16 (in
the proof of L:tt-double).
-/
module

public import TetrominoDeposition.Endgame.FirstSupplyTarget
public import TetrominoDeposition.Endgame.LocalSupplyClosure
public import TetrominoDeposition.Endgame.TripleFirstClosure
public import TetrominoDeposition.Endgame.TripleEndpointsLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Graphical Cell Triple.FirstInterval

universe u

/-- The coordinates of a walk are integrable. -/
lemma walk_integrable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
    (hw : Gaussian.Walk ν d) (i : ℤ) : Integrable (fun X : Profile ℝ => X i) ν := by
  have hG (c : ℝ≥0) : Integrable id (gaussianReal 0 c) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, i = (k : ℤ) ∨ i = -(k : ℤ) := ⟨i.natAbs, by omega⟩
  · exact (Triple.Endpoint.both hw k).1.integrable (hG _)
  · exact (Triple.Endpoint.both hw k).2.integrable (hG _)

/-- The pinned heights vanish at zero, also in law. -/
lemma pinned_output {Ω : Type*} [MeasurableSpace Ω] {Q : Measure (Ω × Profile ℝ)}
    {D : LocalData Ω} {n : ℕ} (hm : AEMeasurable (Triple.pinnedHeight D n) Q) :
    Offers.Pinned (Q.map (Triple.pinnedHeight D n)) := by
  have hs : MeasurableSet {X : Profile ℝ | X 0 = 0} :=
    (measurable_pi_apply 0) (measurableSet_singleton 0)
  exact (ae_map_iff hm hs).mpr (Filter.Eventually.of_forall fun w => by
    simp [Triple.pinnedHeight])

theorem firstSupply : FirstSupply.{u} := by
  intro α hα v B hv hB hT Ω _ P _ N M hM D
  obtain ⟨-, ⟨A, -, hS⟩, -, -, hσL, hνL⟩ := localSupply.{u} α hα v B hv hB hT Ω P N M hM
  obtain ⟨rows, hrows, hfirst⟩ :=
    tripleFirst.{u} α Ω P D hM (hS.mono fun n h => ⟨h.1, h.2.1⟩)
  refine ⟨rows, hrows, fun σ hσ => ?_, fun d ν _ hw => ?_⟩
  · have := hσ.1
    have hstat : ∀ n : ℕ, (P.prod σ).map (Triple.pinnedHeight D n) = σ :=
      fun n => ((hσ.2.2.2.2.2.2 Ω P N M hM n).1).map_eq
    exact ⟨hσ.2.1, hstat, fun d₀ e hd he =>
      (hfirst σ (fun i => (hσ.2.2.2.1 i).1) (hσL σ hσ)).2 (fun _ => σ) hstat d₀ e hd he⟩
  · obtain ⟨hp, h⟩ := hfirst ν (walk_integrable hw) (hνL d ν hw)
    exact ⟨fun n => ⟨hp n, pinned_output (pinned_meas hM n).aemeasurable⟩,
      fun d₀ e hd he => h _ (fun _ => rfl) d₀ e hd he⟩

end TetrominoDeposition.Endgame
