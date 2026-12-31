/-
Le Chen. S6 insertion. Lift ordered probe marginals back to marked configurations. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.AtomExtra

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {b : Band} {ν : Measure Code}

lemma decode_marginal (hp : ∀ᵐ x ∂ν, Proper b x) :
    (ν.map (bits b)).map (decode b) = ν := by
  rw [Measure.map_map (decode_meas _) (bits_meas _)]
  exact (Measure.map_congr (g := id) (hp.mono fun _ hx => decode_bits hx)).trans Measure.map_id

lemma on_image (hp : ∀ᵐ x ∂ν, Proper b x) :
    ∀ᵐ a ∂ν.map (bits b), Proper b (decode b a) ∧ bits b (decode b a) = a := by
  have hm := decode_meas b
  refine (ae_map_iff (bits_meas b).aemeasurable
    (((proper_meas b).preimage hm).inter
      (measurableSet_eq_fun ((bits_meas b).comp hm) measurable_id))).mpr ?_
  filter_upwards [hp] with x hx
  change Proper b (decode b (bits b x)) ∧ bits b (decode b (bits b x)) = bits b x
  rw [decode_bits hx]
  exact ⟨hx,rfl⟩

lemma lift_coupling {ρ : Measure Code} (hν : ∀ᵐ x ∂ν, Proper b x)
    (hρ : ∀ᵐ y ∂ρ, Proper b y) (π : Measure ((Probe → Bool) × (Probe → Bool)))
    [IsProbabilityMeasure π] (h₁ : π.map Prod.fst = ν.map (bits b))
    (h₂ : π.map Prod.snd = ρ.map (bits b)) (ho : ∀ᵐ w ∂π, w.1 ≤ w.2) :
    ∃ η : Measure (Code × Code), IsProbabilityMeasure η ∧
      η.map Prod.fst = ν ∧ η.map Prod.snd = ρ ∧ ∀ᵐ w ∂η, OrderedPair b w := by
  have hm := (decode_meas b).prodMap (decode_meas b)
  refine ⟨_,(Measure.isProbabilityMeasure_map_iff (μ := π) hm.aemeasurable).mpr inferInstance,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    change π.map (decode b ∘ Prod.fst) = ν
    rw [← Measure.map_map (decode_meas b) measurable_fst,h₁,decode_marginal hν]
  · rw [Measure.map_map measurable_snd hm]
    change π.map (decode b ∘ Prod.snd) = ρ
    rw [← Measure.map_map (decode_meas b) measurable_snd,h₂,decode_marginal hρ]
  · have hx := on_image hν
    have hy := on_image hρ
    rw [← h₁] at hx
    rw [← h₂] at hy
    refine (ae_map_iff hm.aemeasurable (pair_meas b)).mpr ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx,
      ae_of_ae_map measurable_snd.aemeasurable hy,ho] with w hw hv h
    exact ⟨hw.1,hv.1,(bits_le hw.1 hv.1).mp (by rw [hw.2,hv.2]; exact h)⟩

end TetrominoDeposition.Shells.Insertion
