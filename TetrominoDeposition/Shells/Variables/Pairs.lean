/-
Le Chen. Two independent copies of a family of observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Bands
public import TetrominoDeposition.Cell.IndependentArray
public import TetrominoDeposition.Cell.Regroup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {Ω : Type*} {A : Type} {E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma indep_pull {f : Ω → A} (hf : MeasurePreserving f P Q)
    {g : ι → A → E} (mg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i => g i ∘ f) P ↔ iIndepFun g Q := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (mg i).comp hf.measurable),
    iIndepFun_iff_map_fun_eq_infinitePi_map mg]
  have eq (i : ι) := (Measure.map_map (mg i) hf.measurable (μ := P)).symm
  let G := fun x i => g i x
  change P.map (G ∘ f) = _ ↔ _
  rw [← Measure.map_map (show Measurable G from Measurable.of_eval mg) hf.measurable]
  simp only [eq, hf.map_eq, G]

lemma side_law (Q : Measure A) [IsProbabilityMeasure Q] (i : Bool) :
    MeasurePreserving (side i) (Q.prod Q) Q := by
  cases i
  · exact measurePreserving_snd
  · exact measurePreserving_fst

lemma side_indep (Q : Measure A) [IsProbabilityMeasure Q] :
    iIndepFun side (Q.prod Q) := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro s A h
  have four : ∀ s : Finset Bool,
      s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = {true,false} := by decide
  rcases four s with rfl|rfl|rfl|rfl
  · simp
  · simp
  · simp
  · simp only [Finset.set_biInter_insert, Finset.set_biInter_singleton,
      Finset.prod_insert (show true ∉ ({false} : Finset Bool) by simp), Finset.prod_singleton]
    rw [show side true ⁻¹' A true ∩ side false ⁻¹' A false = A true ×ˢ A false from rfl,
      Measure.prod_prod, (side_law Q true).measure_preimage (h true (by simp)).nullMeasurableSet,
      (side_law Q false).measure_preimage (h false (by simp)).nullMeasurableSet]

lemma copy_indep {g : Bool → ι → A → E} (mg : ∀ b i, Measurable (g b i))
    (hg : ∀ b, iIndepFun (g b) Q) :
    iIndepFun (fun p : Bool × ι => g p.1 p.2 ∘ side p.1) (Q.prod Q) := by
  refine Cell.independent_array (X := fun b i => g b i ∘ side b)
    (fun b i => (mg b i).comp (side_law Q b).measurable) ?_
    (fun b => (indep_pull (side_law Q b) (mg b)).mpr (hg b))
  exact (side_indep Q).comp (fun b x i => g b i x) (fun b => Measurable.of_eval (mg b))

lemma together_indep {g : ι → A → E} (mg : ∀ i, Measurable (g i))
    (hg : iIndepFun g Q) :
    iIndepFun (fun i (z : A × A) => (g i z.1, g i z.2)) (Q.prod Q) := by
  let X := fun (z : A × A) (p : Bool × ι) => g p.2 (side p.1 z)
  have mx : Measurable X :=
    Measurable.of_eval fun p => (mg p.2).comp (side_law Q p.1).measurable
  have hi := copy_indep (g := fun _ => g) (fun _ => mg) (fun _ => hg)
  have hr := Cell.regroup mx hi (K := fun _ : ι => Bool) (fun i b => (b,i))
    (by rintro ⟨i,a⟩ ⟨j,b⟩ h; cases h; rfl)
  exact hr.comp (fun _ t => (t true, t false)) (fun _ => by fun_prop)

end TetrominoDeposition.Shells.Variables
