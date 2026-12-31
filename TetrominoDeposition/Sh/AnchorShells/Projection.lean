/-
Le Chen. Square IV.2. Integrate away auxiliary clock records while retaining jointly
measurable exceptional sets and the exponential moment for the common filling. Book, Chapter
20.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

variable {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]

/-- An exception survives projection if almost every auxiliary value
fails. This definition also applies when X already includes the cut. -/
def unavoidable (Q : Measure Y) (E : Set (X × Y)) : Set X :=
  {x | Q (Prod.mk x ⁻¹' Eᶜ) = 0}

lemma unavoidable_meas (Q : Measure Y) [SFinite Q] {E : Set (X × Y)}
    (h : MeasurableSet E) : MeasurableSet (unavoidable Q E) :=
  measurableSet_eq_fun (measurable_measure_prodMk_left (ν := Q) h.compl) measurable_const

omit [MeasurableSpace X] in
lemma avoids {Q : Measure Y} {E : Set (X × Y)} {x : X}
    (hx : x ∉ unavoidable Q E) : ∃ y, (x,y) ∉ E :=
  nonempty_of_measure_ne_zero (show Q (Prod.mk x ⁻¹' Eᶜ) ≠ 0 from hx)

lemma unavoidable_pull (P : Measure X) (Q : Measure Y) [SFinite Q]
    {E : Set (X × Y)} (h : MeasurableSet E) :
    ∀ᵐ z ∂P.prod Q, z.1 ∈ unavoidable Q E → z ∈ E := by
  have hm : MeasurableSet {z : X × Y | z.1 ∈ unavoidable Q E → z ∈ E} := by
    simp only [imp_iff_not_or]
    exact (measurable_fst (unavoidable_meas Q h)).compl.union h
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ unavoidable Q E
  · have he : ∀ᵐ y ∂Q, (x,y) ∈ E := hx
    exact he.mono fun _ hy _ => hy
  · exact Eventually.of_forall fun _ hx' => (hx hx').elim

lemma unavoidable_measure (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] {E : Set (X × Y)} (h : MeasurableSet E) :
    P.real (unavoidable Q E) ≤ (P.prod Q).real E := by
  have hf : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  simp only [measureReal_def]
  rw [← hf.measure_preimage (unavoidable_meas Q h).nullMeasurableSet]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (unavoidable_pull P Q h))

omit [MeasurableSpace X] [MeasurableSpace W] in
/-- This commutation with a deterministic parameter is pointwise. It
allows each section to be estimated using its own probability bound. -/
lemma unavoidable_section (Q : Measure Y) (E : Set ((W × X) × Y)) (w : W) :
    Prod.mk w ⁻¹' unavoidable Q E =
      unavoidable Q ((fun z : X × Y => ((w,z.1),z.2)) ⁻¹' E) := rfl

/-- The number of failed tests, with each index charged at most once. -/
def failureExp (A : ℝ) (R : Finset ℕ) (F : ℕ → Set X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (A * ((R.filter fun j => x ∈ F j).card : ℝ)))

lemma failureExp_meas (A : ℝ) (R : Finset ℕ) {F : ℕ → Set X}
    (hF : ∀ j ∈ R, MeasurableSet (F j)) : Measurable (failureExp A R F) := by
  have hm : Measurable (fun x => (R.filter fun j => x ∈ F j).card) := by
    simp only [Finset.card_filter]
    exact Finset.measurable_fun_sum R fun j hj =>
      Measurable.ite (hF j hj) measurable_const measurable_const
  exact (measurable_const.mul ((measurable_of_countable (f := fun n : ℕ => (n:ℝ))).comp hm)).exp.ennreal_ofReal

omit [MeasurableSpace X] [MeasurableSpace Y] in
lemma failureExp_le {A : ℝ} (ha : 0 ≤ A) {R : Finset ℕ}
    {F : ℕ → Set X} {G : ℕ → Set Y} {x : X} {y : Y}
    (h : ∀ j ∈ R, x ∈ F j → y ∈ G j) :
    failureExp A R F x ≤ failureExp A R G y := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_)) ha
  exact fun j hj => by
    obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,h j hj hx⟩

lemma failureExp_mono_ae (P : Measure X) {A : ℝ} (ha : 0 ≤ A) {R : Finset ℕ}
    {F G : ℕ → Set X} (h : ∀ j ∈ R, ∀ᵐ x ∂P, x ∈ F j → x ∈ G j) :
    (∫⁻ x, failureExp A R F x ∂P) ≤ ∫⁻ x, failureExp A R G x ∂P := by
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.mpr fun j : R => h j j.property] with x hx
  exact failureExp_le ha fun j hj => hx ⟨j,hj⟩

lemma unavoidable_moment (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] {A : ℝ} (ha : 0 ≤ A)
    {R : Finset ℕ} {E : ℕ → Set (X × Y)} (h : ∀ j ∈ R, MeasurableSet (E j)) :
    (∫⁻ x, failureExp A R (fun j => unavoidable Q (E j)) x ∂P) ≤
      ∫⁻ z, failureExp A R E z ∂P.prod Q := by
  have hf : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  rw [← hf.lintegral_comp (failureExp_meas A R fun j hj => unavoidable_meas Q (h j hj))]
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.mpr fun j : R => unavoidable_pull P Q (h j j.property)] with z hz
  exact failureExp_le ha fun j hj => hz ⟨j,hj⟩

end TetrominoDeposition.Sh.AnchorShell
