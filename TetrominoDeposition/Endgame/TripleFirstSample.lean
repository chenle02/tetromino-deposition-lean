/-
Le Chen. One common array of rows and both marginals of the coupling. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstMeas
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.FirstInterval

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : unitInterval}
  {data : LocalData Ω}

section
variable [IsProbabilityMeasure P]

lemma reads_ae (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j, Reads (data.N ω) (Cell.marks (data.A ω)) data.v n j (rows data n ω j) := by
  filter_upwards [Cell.search_event (Cell.cell_inputs hc).1] with ω h
  exact array_reads h.1 _ _ n

lemma sites_ae (hc : MarkedClocks θ P data.N data.A) (d : ℝ) (n : ℕ) :
    ∀ᵐ a ∂P.map (rows data n), ∀ j ∈ Gaussian.radius (Offers.window data.B d n),
      (Offers.sites (Offers.cut data.B d n) (a j)).Nonempty := by
  have h : ∀ᵐ a ∂P.map (rows data n), ∀ j, (a j j).1 = true := by
    refine ae_all_iff.mpr fun j => ?_
    have hm : Measurable (fun a : Offers.Rows => (a j j).1) :=
      ((measurable_pi_apply j).comp (measurable_pi_apply j)).fst
    have hs : MeasurableSet {a : Offers.Rows | (a j j).1 = true} :=
      (measurableSet_singleton true).preimage hm
    rw [ae_map_iff (rows_meas hc n).aemeasurable hs]
    filter_upwards [Cell.search_event (Cell.cell_inputs hc).1, reads_ae hc n] with ω hg ha
    exact diagonal (ha j) hg.1
  exact h.mono fun _ ha j hj => ⟨j, Finset.mem_filter.mpr ⟨stay hj, ha j⟩⟩

end

variable (μ : Gaussian.Law) [IsProbabilityMeasure μ]

lemma pair_law (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    (P.prod μ).map (pair data n) = (P.map (rows data n)).prod μ := by
  have h := Measure.map_prod_map_of_aemeasurable P μ (rows_meas hc n).aemeasurable
    (aemeasurable_id : AEMeasurable (id : Profile ℝ → Profile ℝ) μ)
  rw [Measure.map_id] at h
  exact h.symm

lemma marginals (hc : MarkedClocks θ P data.N data.A) (n : ℕ) :
    let γ := (P.prod μ).map (sample data n)
    γ.map Prod.fst = (P.map (rows data n)).prod μ ∧
    γ.map Prod.snd = (P.prod μ).map (pinnedHeight data n) := by
  dsimp only
  rw [Measure.map_map measurable_fst (sample_meas hc n),
    Measure.map_map measurable_snd (sample_meas hc n)]
  exact ⟨pair_law μ hc n, rfl⟩

end TetrominoDeposition.Endgame.Triple.FirstInterval
