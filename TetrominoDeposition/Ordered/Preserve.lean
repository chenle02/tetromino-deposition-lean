module

public import TetrominoDeposition.Ordered.Guard

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
  {J b : ℕ} {ρ : Measure A}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {C q θ : ℝ}

variable {d : Fin J → Fin b → Attempt Ω A} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

def history (B : Blocks Ω F J b) (ν : Measure F) (j : Fin J) (x y : Ω) :=
  ∀ i : Fin J, i < j → ∀ a : Fin b,
    (x ∈ good ν (B.atRadius i a) ↔ y ∈ good ν (B.atRadius i a)) ∧
    (x ∈ B.trial i a ↔ y ∈ B.trial i a)

lemma AttemptFamily.trial_meas (h : AttemptFamily P ν ρ w B d U C q) (j : Fin J) (k : Fin b) :
    MeasurableSet (B.trial j k) := by
  rw [h.trial]
  have hf := h.fixed j k
  exact hf.shell_meas.inter ((h.local_laws j k).exterior_meas hf)

private lemma measurable_all {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {p : α → ι → Prop} (h : ∀ i, MeasurableSet {x | p x i}) :
    MeasurableSet {x | ∀ i, p x i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

private lemma measurable_compare {S : Set Ω} (hs : MeasurableSet S) :
    MeasurableSet {z : Ω × Ω | z.1 ∈ S ↔ z.2 ∈ S} :=
  MeasurableSet.iff (hs.preimage measurable_fst) (hs.preimage measurable_snd)

lemma AttemptFamily.history_meas (h : AttemptFamily P ν ρ w B d U C q) (j : Fin J) :
    MeasurableSet {z : Ω × Ω | history B ν j z.1 z.2} := by
  unfold history
  refine measurable_all fun i => MeasurableSet.imp (MeasurableSet.const (i < j)) ?_
  exact measurable_all fun a => (measurable_compare (h.fixed i a).good_meas).inter
    (measurable_compare (h.trial_meas i a))

omit [IsProbabilityMeasure ρ] in
lemma AttemptFamily.success (h : AttemptFamily P ν ρ w B d U C q) (j : Fin J) (k : Fin b) :
    ∀ᵐ z ∂P.prod ρ, z.1 ∈ U ∩ B.trial j k → z ∈ (d j k).pass ν (B.atRadius j k) →
      let y := (d j k).output z
      mass w z.1 = mass w y ∧ y ∈ good ν (B.atRadius j k) ∧ history B ν j z.1 y := by
  have hf := h.fixed j k
  have hd := h.local_laws j k
  have hj := ae_of_ae_map hd.output_meas.aemeasurable
    (ae_mono hd.density (Measure.ae_smul_measure hf.good_joint _))
  filter_upwards [hd.inner, hd.original, hj, h.earlier j k] with z hi hw hj he
  rintro ⟨hu, ht⟩ ⟨hs, hg, ha⟩
  rw [h.trial] at ht
  have hy : (d j k).output z ∈ good ν (B.atRadius j k) := ⟨hi ht.1, hs⟩
  refine ⟨?_, hy, ?_⟩
  · have hh := hw hu ht.1 ht.2.1.1 ha (hj hy)
    simp only [mass, hh]
  intro i hi' a
  obtain ⟨hfill, hr, hx⟩ := he ht.2.1.2 hg i hi' a
  constructor
  · simp only [good, mem_inter_iff, mem_ofPred_eq, hr, hfill]
  · rw [h.trial]
    exact and_congr hr hx

end TetrominoDeposition.Ordered
