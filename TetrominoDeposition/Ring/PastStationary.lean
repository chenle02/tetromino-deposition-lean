/-
Le Chen. Existence of a stationary law on the space of real profiles based at zero. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.PastMoment
public import TetrominoDeposition.Ring.StationaryCounts
public import TetrominoDeposition.Cell.MovingMark

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma atom_of_mass (hp : 0 < interactionMass μ) :
    ∃ g, Cell.interacting g ∧ 0 < μ.real {g} :=
  Cell.interacting_atom (pos_of_ne_zero fun hz => hp.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz))

lemma mass_of_atom {g : Mark} (hg : Cell.interacting g) (hm : 0 < μ.real {g}) :
    0 < interactionMass μ :=
  hm.trans_le (measureReal_mono (singleton_subset_iff.mpr hg))

lemma fromPast_step (ha : Admissible L μ) {H : Stream L → Surface L}
    (he : ∀ᵐ z ∂streamLaw L μ, ∀ᶠ n in atTop, fromPast n z = H z) :
    ∀ᵐ z ∂streamLaw L μ, relativeStep (H (later 1 z),z 0) = H z := by
  filter_upwards [he,(later_preserving L μ 1).quasiMeasurePreserving.ae he,
    (stream_iid L μ).fits_ae ha] with z hz ht hf
  have hw : Landing.width (z 0).2 < L := hf 1 (z 0) (by simp)
  obtain ⟨n,hn,hs⟩ := (ht.and ((tendsto_add_atTop_nat 1).eventually hz)).exists
  exact (congrArg (fun p => relativeStep (p,z 0)) hn.symm).trans
    ((fromPast_succ n z hw).symm.trans hs)

lemma past_stationary (ha : Admissible L μ)
    (b : Fin (2*L) → Letter L)
    (he : ∀ᵐ z ∂streamLaw L μ, ∀ᶠ n in atTop, fromPast n z = pastState b z) :
    Stationary μ ((streamLaw L μ).map (pastState b)) := by
  let π := (streamLaw L μ).map (pastState b)
  have hx : HasLaw (pastState b) π (streamLaw L μ) :=
    hasLaw_map (pastState_meas b).aemeasurable
  have : IsProbabilityMeasure π := hx.isProbabilityMeasure_iff.mp inferInstance
  refine ⟨⟨this,?_⟩,?_⟩
  · apply (ae_map_iff (pastState_meas b).aemeasurable
      ((measurable_pi_apply (0 : ZMod L)) (measurableSet_singleton (0:ℝ)))).mpr
    filter_upwards with z
    simp [pastState,fromPast,relative]
  · have hi := (head_indep L μ).symm.comp (pastState_meas b) measurable_id
    have hl := hi.hasLaw_prod (hx.comp (later_preserving L μ 1).hasLaw) ((stream_iid L μ).2.2 0)
    simp only [id_eq] at hl
    change countTransition μ 1 π = π
    rw [count_one,← hl.map_eq,Measure.map_map relativeStep_meas
      (((pastState_meas b).comp (later_preserving L μ 1).measurable).prodMk
        (measurable_pi_apply 0))]
    exact Measure.map_congr (fromPast_step ha he)

theorem invariant_exists (ha : Admissible L μ) (hp : 0 < interactionMass μ) :
    ∃ π : Measure (Surface L), Stationary μ π ∧ Spread μ π id := by
  obtain ⟨g,hg,hm⟩ := atom_of_mass hp
  have hw := ha.2 g (fun hz => hm.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz))
  have hr : (resetWord L g).reverse.length = 2*L := by
    rw [List.length_reverse, (reset_shape hw).1]
  obtain ⟨b,hb,he⟩ := word_atom (μ := μ) hr
    (g := g) (fun _ h => reset_mark (List.mem_reverse.mp h))
  have hc : 0 < (wordLaw L μ (2*L)).real {b} := he.symm ▸ (chance_bounds ha hm).1
  have he' := fromPast_eventually ha hg hw hb hc
  exact ⟨_,past_stationary ha b he',past_spread ha hp (pastState_meas b) he'⟩

end TetrominoDeposition.Ring
