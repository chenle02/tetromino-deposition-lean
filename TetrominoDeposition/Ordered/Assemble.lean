module

public import TetrominoDeposition.Ordered.DeterminantTarget
public import TetrominoDeposition.Ordered.ChangeClosure
public import TetrominoDeposition.Ordered.SelectionClosure
public import TetrominoDeposition.Ordered.FrequencyClosure

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {O X F A : Type*} [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {m b : ℕ} {ε η M q C θ c S D R : ℝ}

variable {l r : Experiment (O × X)} [IsProbabilityMeasure τ] [IsProbabilityMeasure Q]
  {T : Tests (Joint O X) m}

lemma AttemptLaws.smaller {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : Weights Ω}
    {r : Radius Ω F} {d : Attempt Ω A} {U V : Set Ω}
    (h : AttemptLaws P ν ρ w V C q r d) (hu : U ⊆ V) :
    AttemptLaws P ν ρ w U C q r d :=
  ⟨h.output_meas, h.outer_meas, h.guard_meas, h.arrays_meas, h.density, h.inner,
    h.original.mono fun _ hz hx => hz (hu hx), fun x hx => h.matching x (hu hx)⟩

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Apply the three conditional reductions to the original list. -/
lemma select_radius {w : Weights (Joint O X)} {r : Fin m → Radius (Joint O X) F}
    {d : Fin m → Attempt (Joint O X) A} (hb : 0 < b) (hm : 10*b ≤ m)
    (hε : 0 ≤ ε) (he : ε ≤ 1) (hC : 0 < C) (hq : 0 < q) (ht : 1 < θ)
    (hk : (θ-1) * (C/q) ≤ 1/2)
    (hf : FrequencyLaws (τ.prod τ) (Q.prod Q) T ε η)
    (hr : RadiusLaws (jointLaw τ Q) ν ρ w T b C q r d)
    (hw : ∀ᵐ z ∂jointLaw τ Q, ∀ k, 0 ≤ (w z k).1 ∧ 0 ≤ (w z k).2)
    (hmass : Measurable (mass w)) (hi : Integrable (mass w) (jointLaw τ Q))
    (hd : Integrable (signed w) (jointLaw τ Q)) (hcap : ∀ᵐ z ∂jointLaw τ Q, mass w z ≤ M^2) :
    let μ := weighted (jointLaw τ Q) w
    let J := m / (2*b)
    ∃ U : Set (Joint O X), μ.real Uᶜ ≤ μ.real T.Vᶜ + M^2 * (η + 4 * (2*ε)^m) ∧
      |∫ z, signed w z ∂jointLaw τ Q| ≤
        μ.real Uᶜ + Real.exp (-((1-θ⁻¹)/4) * J) * (2 * μ.real univ + θ^J * μ.real Uᶜ) := by
  let J := m / (2*b)
  obtain ⟨hj, idx, _, hs, hfreq⟩ := conditionalFrequency m b hb hm
  let B : Blocks (Joint O X) F J b := ⟨fun j k => r (idx j k), fun j k =>
    (r (idx j k)).shell ∩ (d (idx j k)).exterior ν ρ q (r (idx j k))⟩
  let ds := fun j k => d (idx j k)
  obtain ⟨U, hu, huv, hcost, hbudget⟩ := hfreq (O × O) (X × X) F A (τ.prod τ)
    (Q.prod Q) ρ T ε η (M^2) q w B ds hε he (sq_nonneg _) hf hw hi hcap
    (fun x hx j k => hr.candidates x hx (idx j k))
  have h : AttemptFamily (jointLaw τ Q) ν ρ w B ds U C q := by
    refine ⟨fun j k => hr.fixed _, fun i j hij a k => hr.nested _ _ (hs i j hij a k), hu,
      fun j k => (hr.local_laws _).smaller huv, fun _ _ => rfl, hbudget, ?_⟩
    intro j k
    filter_upwards [hr.earlier (idx j k)] with z hz
    exact fun h1 h2 i hij a => hz h1 h2 (idx i a) (hs i j hij a k)
  have hl := (conditionalChanges _ F A (jointLaw τ Q) ν ρ w J b B ds U C q hC hq hmass hi h).2
  obtain ⟨a, ha, ha'⟩ := conditionalSelection _ F (jointLaw τ Q) ν w J b B U (C/q) θ
    hj hb (div_pos hC hq) ht hk hw hd hi hl
  exact ⟨U, hcost, ha.trans ha'⟩

end TetrominoDeposition.Ordered
