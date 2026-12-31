/- Le Chen. P:sh-chord B3. Joining at a past-dependent output under the joint cut law. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.PassageTest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical Cell

namespace Partner

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks} {η : ℝ}

/-- The prescribed joining event can be measured on the record alone. -/
lemma future (hc : Inputs μ P N B) {t : Time} {x : ℤ} {c : ℝ}
    (hj : AtLeast P (1-η) fun ω => ∃ q : ℤ, passage (N ω) (B ω) 0 t x 0 = ↑q ∧ c ≤ q) :
    (P.map (recordOf N B)) (Chord.connectsAt t x 0 c)ᶜ ≤ ENNReal.ofReal η := by
  obtain ⟨E,hE,he,hh⟩ := hj
  rw [Measure.map_apply (record_meas hc) (Chord.connects_meas t x 0 c).compl]
  have hm : P.real Eᶜ ≤ η := by
    rw [probReal_compl_eq_one_sub hE]
    linarith
  refine le_trans (b := P Eᶜ) (measure_mono_ae ?_)
    ((ofReal_measureReal (measure_ne_top P _)).symm.trans_le (ENNReal.ofReal_le_ofReal hm))
  filter_upwards [search_event hc.1] with ω hn hω h
  obtain ⟨q,hq,hc'⟩ := hh ω h
  exact hω ((Chord.connects_iff hn.1 (B ω) t x 0 c).mpr
    ⟨q,((passage_coe hn.1 bot_le).mp hq).1,hc'⟩)

/-- If the past has any eligible output, the bad section in the future
is contained in the failure event at that one output. This argument
does not charge for the number of possible outputs. -/
lemma split {I : Type} [Countable I] (hc : Inputs μ P N B) (a : Time)
    (A D : I → Set Catalogue) (hA : ∀ i, MeasurableSet (A i))
    (hD : ∀ i, MeasurableSet (D i))
    (hm : P.real {ω | ¬ ∃ i, atCut a (recordOf N B ω) ∈ A i} ≤ η)
    (hj : ∀ i, (P.map (recordOf N B)) (D i)ᶜ ≤ ENNReal.ofReal η) (hη : 0 < η) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 2*η ∧
      ∀ ω ∉ E, ∃ i, atCut a (recordOf N B ω) ∈ A i ∧ resumeAt a (recordOf N B ω) ∈ D i := by
  let R := recordOf N B
  let S := {r | ∃ i, r ∈ A i}
  let F := {w : Catalogue × Catalogue | w.1 ∈ S ∧ ¬ ∃ i, w.1 ∈ A i ∧ w.2 ∈ D i}
  have hS : MeasurableSet S := test_exists hA
  have hF : MeasurableSet F := (measurable_fst hS).inter
    (test_exists fun i => (measurable_fst (hA i)).inter (measurable_snd (hD i))).compl
  have hr : Measurable R := record_meas hc
  have ha := (atCut_meas a).comp hr
  have hpair := (cutPair_meas a).comp hr
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (atCut a ∘ R)) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  have he : P ((cutPair a ∘ R) ⁻¹' F) ≤ ENNReal.ofReal η := by
    have hlaw : P.map (cutPair a ∘ R) = (P.map (atCut a ∘ R)).prod (P.map R) :=
      cut_joint hc a
    rw [← Measure.map_apply hpair hF,hlaw,Measure.prod_apply hF]
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal η ∂P.map (atCut a ∘ R) := by
        refine lintegral_mono fun r => ?_
        by_cases h : r ∈ S
        · obtain ⟨i,hi⟩ := h
          exact (measure_mono (show Prod.mk r ⁻¹' F ⊆ (D i)ᶜ from
            fun _ hw hd => hw.2 ⟨i,hi,hd⟩)).trans (hj i)
        · have h0 : Prod.mk r ⁻¹' F = ∅ := eq_empty_of_forall_notMem fun _ hw => h hw.1
          rw [h0,measure_empty]
          exact zero_le
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  have he' : P.real ((cutPair a ∘ R) ⁻¹' F) ≤ η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hη.le)
  refine ⟨((atCut a ∘ R) ⁻¹' S)ᶜ ∪ (cutPair a ∘ R) ⁻¹' F,
    (ha hS).compl.union (hpair hF),(measureReal_union_le _ _).trans ?_,?_⟩
  · have hm' : P.real ((atCut a ∘ R) ⁻¹' S)ᶜ ≤ η := hm
    linarith only [hm',he']
  · intro ω hω
    have hp : atCut a (R ω) ∈ S := by
      by_contra hn
      exact hω (.inl hn)
    by_contra hn
    exact hω (.inr ⟨hp,hn⟩)

end Partner
end TetrominoDeposition.Sh.ChordEdge.Near
