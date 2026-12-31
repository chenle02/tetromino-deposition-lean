/-
Le Chen. The join J2. The good set of S1 holds almost everywhere on films and need not be
measurable. For almost every original system it still holds after new clocks in a box, for
almost every choice of the new clocks and of the partner. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilmSwap

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Copies)
open Cell.Chord (Film frames flags)

/-- Replace the first entry of a pair by the first entry of Φ (x,y), for a map Φ which keeps
the law of (x,y). -/
lemma ae_replace {E : Type*} [MeasurableSpace E] {κ : Measure E} [IsProbabilityMeasure κ]
    {Φ : E × E → E × E} (hΦ : MeasurePreserving Φ (κ.prod κ) (κ.prod κ)) {A : E × E → Prop}
    (hA : ∀ᵐ w ∂κ.prod κ, A w) {R : E × E → Prop} (hR : ∀ᵐ w ∂κ.prod κ, R w) :
    ∀ᵐ x ∂κ, ∀ᵐ u ∂κ.prod κ, A ((Φ (x,u.1)).1,u.2) ∧ R (x,u.1) := by
  have h1 : MeasurePreserving (fun q : (E × E) × E => ((Φ q.1).1,q.2))
      ((κ.prod κ).prod κ) (κ.prod κ) :=
    (measurePreserving_fst.comp hΦ).prod (MeasurePreserving.id κ)
  have h2 : ∀ᵐ q ∂(κ.prod κ).prod κ, A ((Φ q.1).1,q.2) ∧ R q.1 :=
    (h1.quasiMeasurePreserving.ae hA).and (Measure.quasiMeasurePreserving_fst.ae hR)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc : (E × E) × E ≃ᵐ _).symm
      (κ.prod (κ.prod κ)) ((κ.prod κ).prod κ) := (measurePreserving_prodAssoc κ κ κ).symm
  exact Measure.ae_ae_of_ae_prod (h3.quasiMeasurePreserving.ae h2)

/-- The axis read from two films. -/
def axis (x : Film × Film) : AxisZ := Prod.map half half x

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

theorem film_filled (hρ : MarkedClocks α ρ frames flags) (lo hi : ℝ) (F : Set ℤ) {G : Set Copies}
    (hG : ∀ᵐ w ∂(ρ.prod ρ).prod (ρ.prod ρ), axes w ∈ G) :
    ∀ᵐ x ∂ρ.prod ρ, ∀ᵐ u ∂(ρ.prod ρ).prod (ρ.prod ρ),
      (fillBox lo hi F (axis x) (axis u.1),axis u.2) ∈ G := by
  obtain ⟨Φ,hΦ,he⟩ := filmSwapSupply α ρ hρ lo hi F
  filter_upwards [ae_replace hΦ hG he] with x hx
  filter_upwards [hx] with u hu
  obtain ⟨h1,h2⟩ := hu
  have h3 : axis (Φ (x,u.1)).1 = fillBox lo hi F (axis x) (axis u.1) := congrArg Prod.fst h2
  rw [← h3]
  exact h1

/-- All radii at once, together with the original system. -/
theorem film_good (hρ : MarkedClocks α ρ frames flags) (lo hi : ℕ → ℝ) (F : ℕ → Set ℤ)
    {G : Set Copies} (hG : ∀ᵐ w ∂(ρ.prod ρ).prod (ρ.prod ρ), axes w ∈ G) :
    ∀ᵐ x ∂ρ.prod ρ, (∀ᵐ z ∂ρ.prod ρ, (axis x,axis z) ∈ G) ∧
      ∀ j, ∀ᵐ u ∂(ρ.prod ρ).prod (ρ.prod ρ),
        (fillBox (lo j) (hi j) (F j) (axis x) (axis u.1),axis u.2) ∈ G :=
  (Measure.ae_ae_of_ae_prod hG).and (ae_all_iff.mpr fun _ => film_filled hρ _ _ _ hG)

end TetrominoDeposition.Exchange
