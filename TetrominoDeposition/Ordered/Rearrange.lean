module

public import TetrominoDeposition.Ordered.DeterminantTarget
public import Mathlib.MeasureTheory.Integral.Prod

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

lemma pair_law (τ : Measure O) (Q : Measure X) [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] :
    MeasurePreserving rearrange (jointLaw τ Q) ((τ.prod Q).prod (τ.prod Q)) := by
  have h1 := measurePreserving_prodAssoc τ τ (Q.prod Q)
  have h2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q Q)
  have hs : MeasurePreserving Prod.swap (τ.prod Q) (Q.prod τ) := Measure.measurePreserving_swap
  have h3 := hs.prod (MeasurePreserving.id Q)
  have h4 := measurePreserving_prodAssoc Q τ Q
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q (τ.prod Q))
  exact h5.comp (((MeasurePreserving.id τ).prod (h4.comp (h3.comp h2))).comp h1)

lemma separate {f g : O × X → ℝ} (hf : Integrable f (τ.prod Q)) (hg : Integrable g (τ.prod Q)) :
    Integrable (fun z => f (rearrange z).1 * g (rearrange z).2) (jointLaw τ Q) ∧
    (∫ z, f (rearrange z).1 * g (rearrange z).2 ∂jointLaw τ Q) =
      (∫ x, f x ∂τ.prod Q) * ∫ x, g x ∂τ.prod Q := by
  have hp := pair_law τ Q
  have hi := hf.mul_prod hg
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  rw [← integral_map hp.aemeasurable hm, hp.map_eq, integral_prod_mul]

lemma separate_ae {p q : O × X → Prop} (hp : ∀ᵐ x ∂τ.prod Q, p x)
    (hq : ∀ᵐ x ∂τ.prod Q, q x) :
    ∀ᵐ z ∂jointLaw τ Q, p (rearrange z).1 ∧ q (rearrange z).2 := by
  have hh := pair_law τ Q
  have a := (measurePreserving_fst.comp hh).quasiMeasurePreserving.ae hp
  have b := (measurePreserving_snd.comp hh).quasiMeasurePreserving.ae hq
  exact a.and b

omit [IsProbabilityMeasure τ] [IsProbabilityMeasure Q] [MeasurableSpace O] [MeasurableSpace X] in
lemma mass_paired (l r : Experiment (O × X)) (z : Joint O X) :
    mass (paired l r) z = l.sum (rearrange z).1 * r.sum (rearrange z).2 := rfl

end TetrominoDeposition.Ordered
