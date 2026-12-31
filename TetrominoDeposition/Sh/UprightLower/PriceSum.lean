/- Le Chen. I6. Adapted from Sh/Lower/PriceSum. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLowerTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Ties

/-- Sum over exactly the requested set of prices, finite or infinite.
No assumption on the values of X outside this set is needed. -/
lemma price_set_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {X : Ω → ℝ} {F : ℤ → ℝ≥0∞}
    {D : ℤ → ℝ} {ε c : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hE : NullMeasurableSet E P) (hx : AEMeasurable X P)
    (hD : Summable D) (hF : (∑' a, F a) ≤ ENNReal.ofReal ε)
    (hpay : ∀ a : ℤ, c * (P.real {ω | ω ∈ E ∧ X ω = (a:ℝ)/4} - (F a).toReal) ≤ D a)
    (S : Set ℤ) :
    let A := {ω | ω ∈ E ∧ ∃ a ∈ S, X ω = (a:ℝ)/4}
    NullMeasurableSet A P ∧ Summable (fun a : S => D a) ∧
      c * (P.real A - ε) ≤ ∑' a : S, D a := by
  intro A
  let Q := fun a : S => {ω | ω ∈ E ∧ X ω = (a.val:ℝ)/4}
  have hu : A = ⋃ a : S, Q a := by
    ext ω
    constructor
    · rintro ⟨hω,a,ha,hx'⟩
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,hω,hx'⟩
    · intro h
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact ⟨ha.1,a.val,a.property,ha.2⟩
  have hQ (a : S) : NullMeasurableSet (Q a) P :=
    hE.inter (hx.nullMeasurable (measurableSet_singleton ((a.val:ℝ)/4)))
  have hd : Pairwise (Function.onFun (AEDisjoint P) Q) := by
    intro a b hab
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    intro ω ha hb
    have he : (a.val:ℝ) = (b.val:ℝ) := by
      have heq : (a.val:ℝ)/4 = (b.val:ℝ)/4 := ha.2.symm.trans hb.2
      linarith
    exact hab (Subtype.ext (by exact_mod_cast he))
  have hsum : (∑' a : S, P (Q a)) = P A := (measure_iUnion₀ hd hQ).symm.trans
    (congrArg P hu.symm)
  have hπ : HasSum (fun a : S => P.real (Q a)) (P.real A) := by
    have ht : (∑' a : S, P (Q a)) ≠ ⊤ := by rw [hsum]; exact measure_ne_top P A
    have h := ENNReal.hasSum_toReal ht
    rwa [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hsum] at h
  have hds : Summable (fun a : S => D a) := hD.subtype (· ∈ S)
  refine ⟨by rw [hu]; exact NullMeasurableSet.iUnion hQ,hds,?_⟩
  have hs : (∑' a : S, F a) ≤ ENNReal.ofReal ε :=
    (tsum_comp_le_tsum_of_injective (f := fun a : S => a.val) Subtype.val_injective F).trans hF
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hf : Summable (fun a : S => (F a).toReal) := ENNReal.summable_toReal hfin
  have hε' : (∑' a : S, (F a).toReal) ≤ ε := by
    rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin)]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hs
  calc
    _ ≤ c * ((∑' a : S, P.real (Q a)) - ∑' a : S, (F a).toReal) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hπ.tsum_eq.ge hε') hc.le
    _ = ∑' a : S, c * (P.real (Q a) - (F a).toReal) := by
      rw [tsum_mul_left, hπ.summable.tsum_sub hf]
    _ ≤ _ := ((hπ.summable.sub hf).mul_left c).tsum_le_tsum (fun a => hpay a.val) hds

end TetrominoDeposition.Sh.Upright.Ties
