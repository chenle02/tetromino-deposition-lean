/-
Le Chen. P:sh-chord B5. A fresh marked cut, with the old site chosen by the later record.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Powers
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeFixed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open TwoOutputs

lemma prob_mono {S U : Set Ω} (hs : S ≤ᵐ[P] U) : P.real S ≤ P.real U :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)

omit [IsProbabilityMeasure P] in
lemma tail_eq {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {Z : Ω → ℝ} {W : Ω' → ℝ} (hd : IdentDistrib Z W P Q) (z : ℝ) :
    P.real {ω | z ≤ Z ω} = Q.real {ω | z ≤ W ω} :=
  congrArg ENNReal.toReal (hd.measure_mem_eq (measurableSet_Ici (a := z)))

/-- The selected old score has the same law at each integer site.
Integrate first in the old record, keeping the later record fixed. -/
theorem selected_sum (hc : Inputs μ P N B) (t : Time)
    {F : ℤ → Catalogue → ℝ} {G : Catalogue → ℝ} {i : Catalogue → ℤ}
    (hF : ∀ z, Measurable (F z)) (hG : Measurable G) (hi : Measurable i)
    (h : ∀ z, IdentDistrib (F z ∘ atCut t ∘ recordOf N B) (F 0 ∘ recordOf N B) P P) :
    IdentDistrib
      (fun ω => F (i (resumeAt t (recordOf N B ω))) (atCut t (recordOf N B ω)) +
        G (resumeAt t (recordOf N B ω)))
      (fun ω : Ω × Ω => F 0 (recordOf N B ω.1) + G (recordOf N B ω.2)) P (P.prod P) := by
  let f (p : Catalogue × Catalogue) := F (i p.2) p.1 + G p.2
  have hf : Measurable f := by
    have hm : Measurable fun p : Catalogue × ℤ => F p.2 p.1 :=
      measurable_from_prod_countable_left hF
    exact (hm.comp (measurable_fst.prodMk (hi.comp measurable_snd))).add
      (hG.comp measurable_snd)
  have hd := (Trial.law hc t).comp hf
  refine hd.trans ?_
  have hu := record_meas hc
  have hh := hf.comp ((((atCut_meas t).comp hu).prodMap hu))
  have hk : Measurable fun ω : Ω × Ω => F 0 (recordOf N B ω.1) + G (recordOf N B ω.2) :=
    (((hF 0).comp hu).comp measurable_fst).add ((hG.comp hu).comp measurable_snd)
  refine ⟨hh.aemeasurable,hk.aemeasurable,?_⟩
  ext E hE
  rw [Measure.map_apply hh hE,Measure.map_apply hk hE,
    Measure.prod_apply_symm (hh hE),Measure.prod_apply_symm (hk hE)]
  refine lintegral_congr fun ω => ?_
  exact (h (i (recordOf N B ω))).measure_mem_eq
    ((measurable_id.add_const (G (recordOf N B ω))) hE)

/-- Lower bound for a joint event when every selected old record has
conditional success probability at least one half. -/
lemma half_prod {E : Set Ω} {S : Set (Ω × Ω)} (he : MeasurableSet E)
    (hs : MeasurableSet S) (h : ∀ ω ∈ E, 1/2 ≤ P.real (Prod.mk ω ⁻¹' S)) :
    P.real E ≤ 2*(P.prod P).real S := by
  have hl : ENNReal.ofReal (1/2) * P E ≤ P.prod P S := by
    rw [Measure.prod_apply hs,← setLIntegral_const,← lintegral_indicator he]
    refine lintegral_mono fun ω => ?_
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      exact (ENNReal.ofReal_le_ofReal (h ω hw)).trans ENNReal.ofReal_toReal_le
    · rw [indicator_of_notMem hw]
      exact bot_le
  have le := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at le
  simp only [measureReal_def]
  linarith

end TetrominoDeposition.Sh.ChordEdge.FullMoment
