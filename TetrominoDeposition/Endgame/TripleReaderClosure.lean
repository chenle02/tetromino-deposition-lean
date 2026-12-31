/-
Le Chen. One incoming reader before choosing the space and both read laws. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleReaderProbe
public import TetrominoDeposition.Endgame.TripleReaderMoments
public import TetrominoDeposition.Endgame.TripleLocalSamples

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Triple Triple.Incoming

/-- Use the physical reader in both experiments. No cost hypothesis is needed. -/
theorem tripleReader.{u} : TripleReader.{u} := by
  intro v
  refine ⟨⟨reader v, reader_spec v⟩, ?_⟩
  intro g hg α Ω _ P _ data ν _ hv hc hp X a row ρ m f
  have h : ReadsPassage data.v g := hv.symm ▸ hg
  refine ⟨fun n r => ⟨sites_ae h hc n r, costs_ae h hc hp n r⟩, ?_⟩
  intro ε he hb hl r M F L hL
  have hm (n : ℕ) : HasLaw (m n) (M n) (P.prod ν) := ⟨(mid_meas h hc n).aemeasurable, rfl⟩
  have hf (n : ℕ) : HasLaw (f n) (F n) (P.prod ν) := ⟨(new_meas h hc n).aemeasurable, rfl⟩
  constructor
  · refine Physical.at_scale
      (Eventually.of_forall fun n => Physical.coordinate_map (hm n) (measurable_readMiddle (r n)) .loss)
      (fun q hq => ?_)
    obtain ⟨C, hC, ht⟩ := loss_moments h hc hp he hb hl hq hL
    exact ⟨C, hC, ht.mono fun _ hn => hn.1⟩
  · refine Physical.at_scale
      (Eventually.of_forall fun n => Physical.coordinate_map (hf n) (measurable_readFresh (r n)) .loss)
      (fun q hq => ?_)
    obtain ⟨C, hC, ht⟩ := loss_moments h hc hp he hb hl hq hL
    exact ⟨C, hC, ht.mono fun _ hn => hn.2⟩

end TetrominoDeposition.Endgame
