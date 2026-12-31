/-
Le Chen. Two directions on the reference clock space. Book, Chapter 16. From the supplier
check, using the projection lemma of Ring.Join.
-/
module

public import TetrominoDeposition.Endgame.EndDirectionsTarget
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Endgame

/-- Use the line selector at the integer age. Both signs see the
same first projection of the clocks and the same second coordinate. -/
theorem endDirectionsSupply.{u} : EndDirectionsSupply.{u} := by
  intro α Ω _ P _ D B h hB
  rintro ⟨c, C, t₁, hc, hC, choose⟩
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hs : MeasurePreserving Prod.snd (P.prod μ) μ := measurePreserving_snd
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop t₁)] with n hn
  obtain ⟨F, hF, _, useF⟩ := choose (n : Graphical.Time) (by simpa using hn)
  have hp := useF (Ω × ℝ) (P.prod μ) (D.N ∘ Prod.fst) (D.A ∘ Prod.fst) Prod.snd
    (Ring.Join.pull_marked h measurePreserving_fst) hs.hasLaw
    (indepFun_prod (h.1.1.prodMk h.2.1) measurable_id)
  let sample := fun w : Ω × ℝ => ((D.N w.1, Cell.marks (D.A w.1)), w.2)
  have hm : Measurable sample :=
    ((h.1.1.prodMk (Cell.marks_meas.comp h.2.1)).comp measurable_fst).prodMk measurable_snd
  refine ⟨fun τ w => (F τ (sample w)).1, fun τ w => (F τ (sample w)).2, ?_, hp.1, ?_⟩
  · exact fun τ => ⟨((hF τ).comp hm).fst.aemeasurable, ((hF τ).comp hm).snd.aemeasurable⟩
  · intro τ
    simpa only [LocalData.width, hB, NNReal.coe_natCast, Function.comp_apply, sample]
      using hp.2 τ

end TetrominoDeposition.Endgame
