module

public import TetrominoDeposition.Ordered.AdmitFill

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X F A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {P : Measure Ω} {m b : ℕ} {ε η c M S D R C q : ℝ}

variable {T : Tests (O × X) m} {p : Fin m → Patch (O × X) F A Y}
  {w : Weights (O × X)} [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] in
lemma strip_frequency (h : Locality τ Q ν ρ w T p b q)
    (hs : Shells τ Q T p b C q ε η) (ha : Meetings T)
    (hm : Matching τ Q ν ρ T p C q ε) (hq : 0 < q) :
    FrequencyLaws τ Q T ε η := by
  refine ⟨h.regular, ?_, hs.frequency, hm.extra, ⟨?_, ?_⟩, ha.left, ha.right⟩
  · intro i
    rw [hs.event]
    exact ((h.operations i).shell.inter (h.operations i).outer).compl
  · intro i
    rw [h.guard]
    have hd := h.operations i
    exact (hd.guard.inter (measurableSet_le
      (measurable_chance (hd.guard.compl.preimage hd.output)) measurable_const)).compl
  · filter_upwards [h.parity, hm.density, hs.rare] with o hp hd hr
    refine ⟨?_, hp⟩
    intro i
    dsimp only
    rw [h.guard]
    exact guarded_at (h.operations i).output (h.operations i).guard hq (hd i) (hr i)

omit [IsProbabilityMeasure ν] in
lemma radius_laws {l r : Experiment (O × X)} {τ : Measure O} {Q : Measure X}
    [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] {T : Tests (Joint O X) m}
    {p : Fin m → Patch (Joint O X) F A Y}
    (h : Locality (τ.prod τ) (Q.prod Q) ν ρ (paired l r) T p b q)
    (hs : Shells (τ.prod τ) (Q.prod Q) T p b C q ε η) (ho : Options T p)
    (hw : ∀ i, (p i).Windows (jointLaw τ Q) (paired l r))
    (hm : Matching (τ.prod τ) (Q.prod Q) ν ρ T p C q ε) :
    RadiusLaws (jointLaw τ Q) ν ρ (paired l r) T b C q (fun i => (p i).r) (fun i => (p i).d) := by
  refine ⟨fun i => (h.operations i).fixed (hw i) (hs.invariant i),
    local_attempt h hs ho hw hm, ?_, hs.nested, ?_⟩
  · intro x _ i hi
    obtain ⟨he, hx, hg, hl, hr⟩ := hi
    rw [hs.event, notMem_compl_iff] at he
    rw [h.guard, notMem_compl_iff] at hg
    exact ⟨⟨he, hg⟩, (hm.ready i x).mpr ⟨hx, hl, hr⟩⟩
  · intro j
    filter_upwards [h.earlier j] with z hz
    intro hi hu i hs
    obtain ⟨hf, he⟩ := hz hi hu i hs
    exact ⟨hf, he, (h.operations i).trial_factor hf⟩

end TetrominoDeposition.Ordered
