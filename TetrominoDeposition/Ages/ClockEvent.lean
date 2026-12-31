/-
Le Chen. Events determined almost surely by a clock record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

def Reads (X : Diagram Ω) (Y : Ω → ClockField) (A : Set Ω) : Prop :=
  ∃ U : Set ClockField, MeasurableSet U ∧ A =ᵐ[X.law] Y ⁻¹' U

variable {Y Z : Ω → ClockField} {A B : Set Ω}

lemma Reads.congr (h : X.Reads Y A) (he : B =ᵐ[X.law] A) : X.Reads Y B := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨U,hU,he.trans hu⟩

lemma Reads.nullSet (h : X.Reads Y A) (hy : Measurable Y) : NullMeasurableSet A X.law := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨_,hy hU,hu⟩

lemma Reads.inter (h : X.Reads Y A) (h' : X.Reads Y B) : X.Reads Y (A ∩ B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  exact ⟨U ∩ V,hU.inter hV,hu.inter hv⟩

lemma Reads.compl (h : X.Reads Y A) : X.Reads Y Aᶜ := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨Uᶜ,hU.compl,hu.compl⟩

lemma Reads.union (h : X.Reads Y A) (h' : X.Reads Y B) : X.Reads Y (A ∪ B) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  exact ⟨U ∪ V,hU.union hV,hu.union hv⟩

lemma reads_iUnion {ι : Type*} [Countable ι] {S : ι → Set Ω} (h : ∀ i, X.Reads Y (S i)) :
    X.Reads Y (⋃ i, S i) := by
  choose U hU hu using h
  refine ⟨⋃ i, U i,MeasurableSet.iUnion hU,?_⟩
  rw [preimage_iUnion]
  exact EventuallyEqSet.countable_iUnion hu

lemma reads_exists {ι : Type*} [Countable ι] {P : ι → Ω → Prop}
    (h : ∀ i, X.Reads Y {ω | P i ω}) : X.Reads Y {ω | ∃ i, P i ω} := by
  rw [ofPred_exists]
  exact reads_iUnion h

lemma reads_bex {ι : Type*} {F : Finset ι} {P : ι → Ω → Prop}
    (h : ∀ i ∈ F, X.Reads Y {ω | P i ω}) : X.Reads Y {ω | ∃ i ∈ F, P i ω} := by
  have he : {ω | ∃ i ∈ F, P i ω} = {ω | ∃ i : F, P i ω} := by ext; simp
  rw [he]
  exact reads_exists fun i => h i i.property

lemma Reads.restrict (h : X.Reads Y A) (P : Prop) : X.Reads Y {ω | ω ∈ A ∧ P} := by
  by_cases hp : P
  · simp only [hp,and_true]
    exact h
  simp only [hp,and_false,ofPred_false]
  exact ⟨∅,MeasurableSet.empty,Eventually.of_forall fun _ => Iff.rfl⟩

lemma Reads.indep (h : X.Reads Y A) (h' : X.Reads Z B) (hi : IndepFun Y Z X.law) :
    X.law.real (A ∩ B) = X.law.real A * X.law.real B := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := h'
  unfold Measure.real
  rw [measure_congr (hu.inter hv),measure_congr hu,measure_congr hv,
    hi.measure_inter_preimage_eq_mul _ _ hU hV,ENNReal.toReal_mul]

end Diagram

end TetrominoDeposition.Ages
