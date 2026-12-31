/-
Le Chen. The good record and the pinned input give both costs together. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderMiddle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Incoming

open Graphical

variable {Ω : Type*} {data : LocalData Ω} {g : ℕ → Counts × Marks → Offers.Row}

def mid (data : LocalData Ω) (g : ℕ → Counts × Marks → Offers.Row) (n : ℕ) :=
  localMiddle data (g n ∘ Cell.resumeAt n ∘ AtCut.input data) n

def newSample (data : LocalData Ω) (g : ℕ → Counts × Marks → Offers.Row) (n : ℕ) :=
  localFresh data (g n ∘ AtCut.input data) n

variable [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval} {ν : Gaussian.Law}

lemma mid_meas (hg : ReadsPassage data.v g) (hc : MarkedClocks α P data.N data.A)
    (n : ℕ) : Measurable (mid data g n) :=
  AtCut.middle_meas hc (AtCut.row_meas hc n (hg.1 n)) n

lemma new_meas (hg : ReadsPassage data.v g) (hc : MarkedClocks α P data.N data.A)
    (n : ℕ) : Measurable (newSample data g n) :=
  (((hg.1 n).comp (AtCut.input_meas hc)).comp measurable_fst).prodMk
    (measurable_snd.prodMk (AtCut.gain_meas hc n 0))

variable [IsProbabilityMeasure P]

lemma sites_ae (hg : ReadsPassage data.v g) (hc : MarkedClocks α P data.N data.A)
    (n r : ℕ) : ∀ᵐ z ∂P.map (g n ∘ AtCut.input data), (Offers.sites r z).Nonempty := by
  have hm : Measurable (fun z : Offers.Row => (z 0).1) := (measurable_pi_apply 0).fst
  have hz : ∀ᵐ z ∂P.map (g n ∘ AtCut.input data), (z 0).1 = true := by
    have hs : MeasurableSet {z : Offers.Row | (z 0).1 = true} :=
      (measurableSet_singleton true).preimage hm
    rw [ae_map_iff ((hg.1 n).comp (AtCut.input_meas hc)).aemeasurable hs]
    filter_upwards [Cell.search_event (Cell.cell_inputs hc).1] with ω h
    exact zero_flag (initial hg h.1 (Cell.marks (data.A ω)) n) h.1 bot_le
  exact hz.mono fun _ h => ⟨0, Finset.mem_filter.mpr ⟨Offers.zero_in _, h⟩⟩

lemma costs_ae (hg : ReadsPassage data.v g) (hc : MarkedClocks α P data.N data.A)
    (hp : Offers.Pinned ν) (n r : ℕ) :
    ∀ᵐ w ∂P.prod ν,
      readFresh r (newSample data g n w) .loss = data.loss .start n 0 r w ∧
      0 ≤ readMiddle r (mid data g n w) .loss ∧
      readMiddle r (mid data g n w) .loss ≤ data.loss .path (2 * (n : Time)) 0 r w := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Cell.search_event (Cell.cell_inputs hc).1),
    Measure.quasiMeasurePreserving_snd.ae hp] with w h hw
  exact ⟨fresh_cost data (g n ∘ AtCut.input data) n r w h.1 hw (initial hg h.1 _ n),
    middle_cost data (g n ∘ Cell.resumeAt n ∘ AtCut.input data) n r w h.1 hw (later hg h.1 _ n)⟩

end TetrominoDeposition.Endgame.Triple.Incoming
