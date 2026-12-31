/-
Le Chen. P:sh-chord B1. Measurable witnesses from outer bounds. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.BoxesTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c : ℝ} {E F : Ω → Prop}

/-- A measurable envelope removes the failure set without increasing its mass. -/
lemma AtLeast.of_failure (h : P.real {ω | ¬ E ω} ≤ 1 - a) : AtLeast P a E := by
  let S := {ω | ¬ E ω}
  refine ⟨(toMeasurable P S)ᶜ, (measurableSet_toMeasurable P S).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable P S),
      Measure.real, measure_toMeasurable]
    exact le_sub_comm.mpr h
  · intro ω hω
    exact of_not_not fun h' => hω (subset_toMeasurable P S h')

lemma AtLeast.failure (h : AtLeast P a E) : P.real {ω | ¬ E ω} ≤ 1 - a := by
  obtain ⟨S,hs,ha,he⟩ := h
  refine (measureReal_mono (μ := P) (s₁ := {ω | ¬ E ω}) (s₂ := Sᶜ)
     fun ω hω hx => hω (he ω hx)).trans ?_
  rw [probReal_compl_eq_one_sub hs]
  exact sub_le_sub_left ha _

lemma AtLeast.of_outer {S : Set Ω} (h : P.real S ≤ 1 - a)
    (he : ∀ᵐ ω ∂P, ω ∉ S → E ω) : AtLeast P a E := by
  apply AtLeast.of_failure
  refine le_trans (ENNReal.toReal_mono (measure_ne_top P S) (measure_mono_ae ?_)) h
  filter_upwards [he] with ω hω
  exact fun hx => of_not_not fun h' => hx (hω h')

omit [IsProbabilityMeasure P] in
lemma AtLeast.weaken (h : AtLeast P a E) (hab : b ≤ a) (he : ∀ ω, E ω → F ω) :
    AtLeast P b F := by
  obtain ⟨S,hs,ha,hE⟩ := h
  exact ⟨S,hs,hab.trans ha,fun ω hω => he ω (hE ω hω)⟩

lemma AtLeast.both (h : AtLeast P a E) (h' : AtLeast P b F) (hc : c ≤ a + b - 1) :
    AtLeast P c fun ω => E ω ∧ F ω := by
  apply AtLeast.of_failure
  refine le_trans (measureReal_mono ?_)
    ((measureReal_union_le {ω | ¬ E ω} {ω | ¬ F ω}).trans
      ((add_le_add h.failure h'.failure).trans (by linarith)))
  intro ω hw
  exact or_iff_not_imp_left.mpr fun he hf => hw ⟨of_not_not he,hf⟩

lemma AtLeast.some (h : AtLeast P a E) (ha : 0 < a) : ∃ ω, E ω := by
  by_contra! he
  have h' := h.failure
  rw [show {ω | ¬ E ω} = univ from eq_univ_of_forall he, probReal_univ] at h'
  linarith

end TetrominoDeposition.Sh.ChordEdge
