module

public import TetrominoDeposition.Ordered.Sections
public import TetrominoDeposition.Ordered.Signatures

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

omit [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure ρ] in
lemma match_on_input (ops : ∀ i, (p i).Operations (τ.prod Q) ν ρ w)
    (hs : Shells τ Q T p b C q ε η) (ho : Options T p)
    (hm : Matching τ Q ν ρ T p C q ε) (i : Fin m) {x : O × X} (hx : x ∈ T.V)
    (he : x ∈ (p i).E) (hr : x ∈ (p i).d.ready) :
    ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal (2*q) ≤ ρ H ∧
    ∀ a ∈ H, (x, (p i).d.output (x,a)) ∈ (p i).d.arrays ∧
      ∀ᵐ f ∂ν, (p i).r.fill ((p i).d.output (x,a)) f ∈ (p i).r.shell →
        (p i).r.fill ((p i).d.output (x,a)) f ∈ (p i).r.joint := by
  obtain ⟨H, hH, hμ, ha⟩ := hm.success i x (hs.paths i x he) (ho.eligible x hx i) hr
  refine ⟨H, hH, hμ, ?_⟩
  intro a h
  obtain ⟨horig, hf⟩ := ha a h
  refine ⟨(ops i).original_pair horig, ?_⟩
  filter_upwards [(ops i).fresh x a, hf] with f hfresh hmatch
  intro hsh
  exact (ops i).joint (hmatch (hs.paths i _ ⟨hfresh hsh, (ops i).outer_fill x f he.2⟩))

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] in
lemma local_attempt (h : Locality τ Q ν ρ w T p b q)
    (hs : Shells τ Q T p b C q ε η) (ho : Options T p)
    (hw : ∀ i, (p i).Windows (τ.prod Q) w)
    (hm : Matching τ Q ν ρ T p C q ε) (i : Fin m) :
    AttemptLaws (τ.prod Q) ν ρ w T.V C q (p i).r (p i).d := by
  have h₀ := h.operations i
  refine ⟨h₀.output, h₀.outer, h₀.guard, h₀.arrays, density_joint h₀.output
    (hm.density.mono fun o hh => hh i), h₀.strip, ?_, ?_⟩
  · filter_upwards [h₀.unchanged] with z hz
    intro hx hi hu ha hj
    funext k
    have hsig := ((h₀.array_test _ _).mp ha k).2
    have hout := ((h₀.window_test _ k).mp (hj k)).1 k
    exact (hw i).change _ _ k (ho.visit _ hx i ⟨hi, hu⟩ k) hout (hz k) hsig
  · exact fun _ hx hi hu hr => match_on_input h.operations hs ho hm i hx ⟨hi, hu⟩ hr

end TetrominoDeposition.Ordered
