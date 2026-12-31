/-
Le Chen. One space of randomness for all radii. The data of X10 at each radius have their
own space; they are read from the coordinates of the product. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Served

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales)
open Cell (Tag)
open Match (Adds Bounds)

variable {R R' : Type} [MeasurableSpace R] [MeasurableSpace R'] {ρ : Measure R}
  {ρ' : Measure R'} {c : Clock × Clock → R → Clock × Clock} {S : Scales} {r D : ℝ}
  {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}

/-- The change read from another randomness. -/
def drawn (f : R' → R) {Y : Type} (c : Clock × Clock → R → Y) : Clock × Clock → R' → Y :=
  fun X a => c X (f a)

lemma drawn_adds {f : R' → R} (hf : Measurable f) (H : Adds S r D pts c) :
    Adds S r D (drawn f pts) (drawn f c) where
  meas := H.meas.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  reads X Y h a := H.reads X Y h (f a)
  inside X a k := H.inside X (f a) k
  adds X a k t z := H.adds X (f a) k t z

lemma drawn_law [SFinite ρ] [SFinite ρ'] {μ : Measure (Clock × Clock)} [SFinite μ] {f : R' → R}
    (hf : MeasurePreserving f ρ' ρ) (hc : Measurable (uncurry c)) {M : ENNReal}
    (h : (μ.prod ρ).map (uncurry c) ≤ M • μ) :
    (μ.prod ρ').map (uncurry (drawn f c)) ≤ M • μ := by
  have hp := (MeasurePreserving.id μ).prod hf
  have e : uncurry (drawn f c) = uncurry c ∘ Prod.map id f := rfl
  rw [e, ← Measure.map_map hc hp.measurable, hp.map_eq]
  exact h

lemma drawn_rewards {f : R' → R} (hf : MeasurePreserving f ρ' ρ) {g : Set (Clock × Clock)}
    {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {v h w D₀ ξ ξ' t q σ : ℝ} {X : Clock × Clock}
    (H : Rewards ρ c g E Φ S v r D h w D₀ ξ ξ' t q σ X) :
    Rewards ρ' (drawn f c) g E Φ S v r D h w D₀ ξ ξ' t q σ X := by
  intro hX L K s h1 h2 h3 h4
  obtain ⟨J, m1, m2, m3⟩ := H hX L K s h1 h2 h3 h4
  refine ⟨f ⁻¹' J, hf.measurable m1, ?_, fun a ha => m3 (f a) ha⟩
  rwa [hf.measure_preimage m1.nullMeasurableSet]

/-- One space of randomness for finitely many radii: the data of X10 at the i-th radius, read
from the i-th coordinate of the product. -/
theorem pool {m : ℕ} {μ : Measure (Clock × Clock)} [SFinite μ] {R : Fin m → Type}
    [∀ i, MeasurableSpace (R i)] (ρ : ∀ i, Measure (R i)) [∀ i, IsProbabilityMeasure (ρ i)]
    {rad : Fin m → ℝ} {pts : ∀ i, Clock × Clock → R i → Bool → Set (ℝ × Tag)}
    {c : ∀ i, Clock × Clock → R i → Clock × Clock} {M : ENNReal} {g : Fin m → Set (Clock × Clock)}
    {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {v h w D₀ ξ ξ' t q : ℝ} {σ : Fin m → ℝ}
    (HA : ∀ i, Adds S (rad i) D (pts i) (c i))
    (HM : ∀ i, (μ.prod (ρ i)).map (uncurry (c i)) ≤ M • μ)
    (HX : ∀ i, ∀ᵐ X ∂μ, Rewards (ρ i) (c i) (g i) E Φ S v (rad i) D h w D₀ ξ ξ' t q (σ i) X) :
    ∃ (R' : Type) (_ : MeasurableSpace R') (κ : Measure R') (_ : IsProbabilityMeasure κ)
      (pts' : Fin m → Clock × Clock → R' → Bool → Set (ℝ × Tag))
      (c' : Fin m → Clock × Clock → R' → Clock × Clock),
      (∀ i, Adds S (rad i) D (pts' i) (c' i)) ∧
      (∀ i, (μ.prod κ).map (uncurry (c' i)) ≤ M • μ) ∧
      ∀ i, ∀ᵐ X ∂μ, Rewards κ (c' i) (g i) E Φ S v (rad i) D h w D₀ ξ ξ' t q (σ i) X := by
  have hf (i : Fin m) : MeasurePreserving (eval i) (Measure.pi ρ) (ρ i) :=
    measurePreserving_eval ρ i
  exact ⟨∀ i, R i, inferInstance, Measure.pi ρ, inferInstance, fun i => drawn (eval i) (pts i),
    fun i => drawn (eval i) (c i), fun i => drawn_adds (hf i).measurable (HA i),
    fun i => drawn_law (hf i) (HA i).meas (HM i),
    fun i => (HX i).mono fun X hX => drawn_rewards (hf i) hX⟩

end TetrominoDeposition.Exchange.Radii
