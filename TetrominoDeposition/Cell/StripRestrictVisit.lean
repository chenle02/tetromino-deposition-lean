/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A F E : Set Ω} {w D : Ω → ℝ} {B S R π C : ℝ}

omit [IsProbabilityMeasure P] in
lemma visit_integrable (he : NullMeasurableSet E P) (hw : AEMeasurable w P)
    (hf : ∀ᵐ ω ∂P, w ω = 0 ∨ w ω = 1) (hd : Integrable D P) :
    Integrable (E.indicator (fun ω => w ω * |D ω|)) P := by
  refine (hd.abs.bdd_mul (c:=1) hw.aestronglyMeasurable ?_).indicator₀ he
  filter_upwards [hf] with ω hω
  rcases hω with hω|hω <;> simp [hω]

lemma visit_loss (ha : NullMeasurableSet A P) (hr : NullMeasurableSet F P)
    (he : NullMeasurableSet E P) (hw : AEMeasurable w P)
    (hf : ∀ᵐ ω ∂P, w ω = 0 ∨ w ω = 1) (hd : Integrable D P) (hB : 0 ≤ B)
    (hb : ∀ᵐ ω ∂P, |D ω| ≤ 4*B) :
    (∫ ω in (A \ F)ᶜ, E.indicator (fun x => w x * |D x|) ω ∂P) ≤
      (P.real {ω | w ω = 1 ∧ ω ∉ A} + P.real F) * (4*B) := by
  let Z := {ω | w ω = 1 ∧ ω ∉ A}
  let V := E.indicator (fun x => w x * |D x|)
  have hz : NullMeasurableSet (Z ∪ F) P :=
    ((hw.nullMeasurable (measurableSet_singleton 1)).inter ha.compl).union hr
  have hu : NullMeasurableSet (A \ F)ᶜ P := (ha.diff hr).compl
  have h : (∫ ω, (A \ F)ᶜ.indicator V ω ∂P) ≤
      ∫ ω, (Z ∪ F).indicator (fun _ => 4*B) ω ∂P := by
    refine integral_mono_ae ((visit_integrable he hw hf hd).indicator₀ hu)
      ((integrable_const _).indicator₀ hz) ?_
    filter_upwards [hf,hb] with ω hf' hb'
    have hn := indicator_nonneg (s:=Z ∪ F) (f:=fun _ => 4*B) (fun _ _ => by positivity) ω
    by_cases hω : ω ∈ (A \ F)ᶜ
    · rw [indicator_of_mem hω]
      by_cases hE : ω ∈ E
      · unfold V
        rw [indicator_of_mem hE]
        rcases hf' with h|h
        · rw [h,zero_mul]
          exact hn
        have hz' : ω ∈ Z ∪ F := by
          by_cases hu' : ω ∈ F
          · exact .inr hu'
          exact .inl ⟨h,fun ha' => hω ⟨ha',hu'⟩⟩
        rw [indicator_of_mem hz',h,one_mul]
        exact hb'
      · rw [show V ω = 0 from indicator_of_notMem hE _]
        exact hn
    · rw [indicator_of_notMem hω]
      exact hn
  rw [integral_indicator₀ hu,integral_indicator₀ hz,setIntegral_const,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (measureReal_union_le Z F) (by positivity))

end StripRestrict

end TetrominoDeposition.Cell
