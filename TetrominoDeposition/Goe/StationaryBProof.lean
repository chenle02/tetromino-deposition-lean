/- T:goe-flat. Preservation of the Brownian law, E:goe-stationary-2. -/
module

public import TetrominoDeposition.Goe.StationaryBFinite

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe

open StationaryB

/-- U4(b) for a single limiting slice, centred with the given v. Take the stationary law
σ furnished by LineConstants, then identify its variance rate with the supplied D by uniqueness. -/
theorem stationaryB (constants : LineConstantsTarget.{0}) (growth : LineGrowth)
    (lattice : LatticeTarget.{0}) (scaling : ProfileScaling) : StationaryBTarget := by
  intro α ha v D hv hD _ T _ μ _ N A hm n hp hn Ω _ P _ K h hh lim strip S _ Q _ B hb
  refine ⟨max_ae growth hh lim strip hb, ?_⟩
  obtain ⟨_, v', _, σ, hσ, D', _, book, unique, _, _, _, _, rough, _⟩ := constants α ha
  obtain rfl := unique D hD
  have gs : GrowthStationary.{0} α σ := book.2.2.1
  obtain ⟨β, hβ, law, hs⟩ := (scaling α ha σ D book.1 book.2.2.2.1).1
  obtain ⟨X, he, hx⟩ := along hb law hs hn
  let Z := fun q : Ω × S => pinned (step h (K q.1)) (B q.2)
  have hz : AEMeasurable Z (P.prod Q) := pinned_meas lim hb
  refine ⟨hz, hb.measurable.aemeasurable, ?_⟩
  have prob : IsProbabilityMeasure (Q.map B) :=
    (Measure.isProbabilityMeasure_map_iff hb.measurable.aemeasurable).mpr inferInstance
  refine IsProjectiveLimit.unique (P := fun J => (Q.map B).map J.restrict)
    (fun J => ?_) (fun _ => rfl)
  change ((P.prod Q).map Z).map J.restrict = (Q.map B).map J.restrict
  rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hz,
    Measure.map_map (Finset.measurable_restrict J) hb.measurable]
  exact tendstoInDistribution_unique _
    (candidate_finite lattice growth ha hv hm rough gs hh hp hn hb he hx lim strip J)
    (stationary_finite hm gs hp hn hb he hx h J)

/-- On the actual witnesses provided by U3 the conclusion is the zero-drift
clause of U1, with one subsequence for all h. -/
theorem candidate_zeroDrift (constants : LineConstantsTarget.{0}) (growth : LineGrowth)
    (lattice : LatticeTarget.{0}) (scaling : ProfileScaling)
    {α : unitInterval} (ha : 0 < (α : ℝ)) {v : ℝ → ℝ} (hv : Mix.PhysicalSpeed.{0} α v)
    {D : ℝ≥0} (hD : StepVarianceAt.{0} α D) (hd : 0 < D)
    {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    {N : T → Graphical.Counts} {A : T → Cell.Bits} (hm : MarkedClocks α μ N A)
    {n : ℕ → ℝ} (hp : ∀ m, 0 < n m) (hn : Tendsto n atTop atTop)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : Ω → Field} (hk : CandidateField P K) (hl : LatticeLimit μ N A (v 0) n P K) :
    ZeroDrift P K D :=
  zeroDrift_of_slices (stationaryB constants growth lattice scaling) ha hv hD hd hm hp hn hk hl

end TetrominoDeposition.Goe
