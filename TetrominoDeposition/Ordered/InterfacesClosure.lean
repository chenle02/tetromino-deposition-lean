module

public import TetrominoDeposition.Ordered.StripTests
public import TetrominoDeposition.Ordered.PolynomialClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω O X F A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace X]
  [MeasurableSpace F] [MeasurableSpace A] {τ : Measure O} {Q : Measure X}
  {ν : Measure F} {ρ : Measure A} {P : Measure Ω} {m b : ℕ} {ε η c M S D R C q : ℝ}

lemma TimeInput.bounds {e : Experiment Ω} {u : ℝ}
    (ht : TimeInput e P c M S R u) (ho : OutsideInput e P c R u)
    (hd : DiscardInput e P c D) : e.Bounds P c M S D R := by
  obtain ⟨hx, hy, hl⟩ := ho
  obtain ⟨hm, he⟩ := hd
  obtain ⟨hu, hv⟩ := ht.truncate
  exact ⟨ht.x_meas, ht.y_meas, hm, ht.x_int, ht.y_int, ht.range, he,
    (sub_nonneg.mp hu).trans hx, hy, by linarith, ht.total⟩

/-- Conditional uniform polynomial estimate using the six explicit
interfaces and fixed clock geometry. -/
theorem conditionalInterfaces : ConditionalInterfaces := by
  intro L H hl hh
  obtain ⟨ε, hε, he, hc⟩ := conditionalPolynomial.2 L H hl hh
  refine ⟨ε, hε, he, ?_⟩
  intro b C q d hb hC hq hd hd'
  obtain ⟨θ, _, _, γ, hg, hp⟩ := hc b C q d hb hC hq hd hd'
  refine ⟨γ, hg, ?_⟩
  intro n m η c M S D R hη hc hM hS hD hs O X F A Y _ _ _ _ τ Q ν ρ _ _ _ _
    l r u₁ u₂ T p P ht₁ ht₂ ho₁ ho₂ hd₁ hd₂ hv hg hsh hw ho ha hm
  have hf := strip_frequency hg hsh ha hm hq
  have hr := radius_laws hg hsh ho hw hm
  exact (hp n m η c M S D R hη hc hM hS hD hs).2 O X F A τ Q ν ρ l r T _ _
    (ht₁.bounds ho₁ hd₁) (ht₂.bounds ho₂ hd₂) hv hf hr

end TetrominoDeposition.Ordered
