/-
Le Chen. T:sh-order. Keep the old sample fixed when applying the conditional
success estimate (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.Contacts.FieldChange
public import TetrominoDeposition.Sh.Contacts.Suitable

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open AnchorTest (returns fast twoFast band)
open Cell (ClockField fieldOf)
open Cell.SpatialTest (IsLocal box)
open Cell.BoxRedraw (redraw)
open Cell.Competition (countsOf)
open Cell.Slab (Lengths)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Time} {i : ℤ} {w ℓ : ℕ} {b v : ℝ}

/-- A successful new field earns the demanded charge. The event in the
conclusion can be chosen after the old sample and its winner are known. -/
def Available (P : Measure Ω) (N : Ω → Counts) (x : Ω) (s l : Time) (i : ℤ)
    (w v b r : ℝ) : Prop :=
  ∀ E : Counts → Prop, (∀ n : Counts, good n → Change n (N x) s (s+l) i w →
    returns n s l i w ((v+b) * l) →
    (¬ twoFast n v s l i w (0.995 * b * l)) →
    (¬ ∃ p, fast n v s l i w (3 * b * l) p) → E n) →
    ENNReal.ofReal (Real.exp (-(1.2 * l * r))) ≤
      P {y | E (countsOf (redraw (band i w) s (s+l) (fieldOf (N x) full) (fieldOf (N y) full)))}

lemma available_test (hc : MarkedClocks 1 P N (fun _ => full)) {I : ℝ → ℝ}
    {ρ lam A C h : ℝ} (hl : Lengths I ρ lam A C h b w ℓ)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hlam : 0 < lam) (hh : SuccessRates.threshold C lam ≤ h)
    (hv : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' → anchorSpeed P' N' 0 = v)
    {F : Set ClockField} (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      let v' := anchorSpeed P' N' 0
      Real.exp (-(1.1 * ℓ * I b)) ≤ P'.real {x | fieldOf (N' x) full ∈ F} ∧
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v'+b) * ℓ)) ∧
      P'.real {x | twoFast (N' x) v' s ℓ i w (0.995 * b * ℓ)} ≤ Real.exp (-(1.75 * ℓ * I b)) ∧
      P'.real {x | ∃ p, fast (N' x) v' s ℓ i w (3 * b * ℓ) p} ≤ Real.exp (-(1.75 * ℓ * I b))) :
    ∃ U : Set ClockField,
      IsLocal (box (s+ℓ) ℓ i ((w : ℝ) + 4 * (73 * (ℓ : ℝ)))) U ∧
      P {x | fieldOf (N x) full ∈ U} ≤ ENNReal.ofReal (Real.exp (-(1/4 * ℓ * I b))) ∧
      ∀ᵐ x ∂P, fieldOf (N x) full ∉ U → Available P N x s ℓ i w v b (I b) := by
  obtain ⟨U,V,hU,hP,hQ,hG⟩ := suitable hc hl hA hC hlam hh hv loc hF
  refine ⟨U,hU,hP,?_⟩
  filter_upwards [hQ, field_change_ae hc s ℓ i w] with x hq hch
  intro hx E hE
  simp only [NNReal.coe_natCast]
  apply (hq hx).trans
  apply measure_mono_ae
  filter_upwards [hch] with y hy
  intro hey
  obtain ⟨hg,hchange,M,hquiet,he⟩ := hy
  rw [← he] at hey
  obtain ⟨h₁,h₂,h₃⟩ := hG _ M hg hquiet hey
  exact hE _ hg hchange (by simpa only [NNReal.coe_natCast] using h₁)
    (by simpa only [NNReal.coe_natCast] using h₂) (by simpa only [NNReal.coe_natCast] using h₃)

end TetrominoDeposition.Sh.Contacts
