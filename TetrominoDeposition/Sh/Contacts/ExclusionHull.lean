/-
Le Chen. T:sh-order. An exceptional set for arbitrarily located fast portions.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorTestsTarget
public import TetrominoDeposition.Cell.SlabWinSet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open ProbabilityTheory
open AnchorTest (returns fast twoFast)
open Cell (Bits ClockField fieldOf clocksOf SitePaths)
open Cell.Competition (countsOf)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s ℓ : Time} {i : ℤ} {w : ℕ} {b v : ℝ}

lemma full_ae {M : Ω → Bits} (hc : MarkedClocks 1 P N M) :
    ∀ᵐ x ∂P, M x = full := by
  have hall : ∀ᵐ x ∂P, ∀ j, M x j = true := by
    apply ae_all_iff.mpr
    intro j
    have hm := hc.2.2.2.2 j
    rw [bernoulliMeasure_one] at hm
    exact hasLaw_dirac_iff.mp hm
  exact hall.mono fun x hx => funext hx

/-- A field with the prescribed return test and no actual return can
be discarded on a measurable null set, even under a later redraw. -/
lemma return_hull (hc : MarkedClocks 1 P N (fun _ => full))
    {F : Set ClockField} (mF : MeasurableSet F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      ∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v+b) * ℓ)) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {x | fieldOf (N x) full ∈ T} ≤ 0 ∧
      ∀ x, SitePaths x → x ∈ F → x ∉ T → returns (countsOf x) s ℓ i w ((v+b) * ℓ) := by
  obtain ⟨T,mT,hT,hb⟩ := Cell.Slab.hull_on.{u} hc mF (e := 0)
    (Q := fun n _ => ¬ returns n s ℓ i w ((v+b) * ℓ)) (by
      intro Ω' _ P' _ N' B' hc'
      refine le_of_eq (measure_eq_zero_iff_ae_notMem.mpr ?_)
      filter_upwards [full_ae hc',hF Ω' P' N' hc'.1] with x h₁ h₂ hx
      exact hx.2 (h₂ (h₁ ▸ hx.1)))
  exact ⟨T,mT,hT,fun x hx hf h => Classical.byContradiction fun hn => h (hb x hx hf hn)⟩

/-- In the exterior argument the redraw may be checked on arbitrary
site paths. Include bad counts in the hull to recover regularity there. -/
lemma fast_hull (hc : MarkedClocks 1 P N (fun _ => full))
    {e : ℝ≥0∞}
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      P' {x | twoFast (N' x) v s ℓ i w (0.995 * b * ℓ)} ≤ e ∧
      P' {x | ∃ p, fast (N' x) v s ℓ i w (3 * b * ℓ) p} ≤ e) :
    ∃ T : Set ClockField, MeasurableSet T ∧ P {x | fieldOf (N x) full ∈ T} ≤ e + e ∧
      ∀ x, SitePaths x → x ∉ T → regular (countsOf x) ∧
        ¬ twoFast (countsOf x) v s ℓ i w (0.995 * b * ℓ) ∧
        ¬ ∃ p, fast (countsOf x) v s ℓ i w (3 * b * ℓ) p := by
  obtain ⟨T,mT,hT,hb⟩ := Cell.field_hull.{u} hc (e := e + e)
    (Bad := fun n _ => ¬ regular n ∨ twoFast n v s ℓ i w (0.995 * b * ℓ) ∨
      ∃ p, fast n v s ℓ i w (3 * b * ℓ) p) (by
      intro Ω' _ P' _ N' B' hc'
      obtain ⟨h₁,h₂⟩ := hF Ω' P' N' hc'.1
      refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add h₁ h₂))
      filter_upwards [regular_ae hc'.1] with x hx he
      exact Or.resolve_left he (not_not.mpr hx))
  refine ⟨T,mT,hT,fun x hx he => ?_⟩
  have h := mt (hb x hx) he
  exact ⟨not_not.mp (not_or.mp h).1,not_or.mp (not_or.mp h).2⟩

end TetrominoDeposition.Sh.Contacts
