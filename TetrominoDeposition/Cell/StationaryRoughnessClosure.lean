/-
Le Chen. Assemble the stationary profile bounds on one law. F16, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.StationaryRoughnessTarget
public import TetrominoDeposition.Cell.StationaryPhysicalTransfer
public import TetrominoDeposition.Cell.StationaryMomentsClosure

@[expose] public section

namespace TetrominoDeposition.Cell

universe u

/-- Use the physical law of the given limit for the moment estimates
and for evolution on every fresh marked clock space. -/
theorem stationaryRoughnessSupply : StationaryRoughnessSupply.{u} := by
  intro Ω _ X ν hlim hinv hflat hlower
  have hσ := StationaryPhysicalProof.supply X ν hlim hinv
  obtain ⟨hm, ⟨C, hC, upper⟩, lower⟩ := stationaryMomentsSupply X ν hlim hσ hflat
  obtain ⟨c, hc, hlow⟩ := lower hlower
  obtain ⟨hprob, hpin, hshift, hmean, _⟩ := hσ
  refine ⟨hprob, hpin, hshift, hmean, ?_, hm,
    StationaryPhysicalProof.transfer X ν hlim hinv⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn
  obtain ⟨hint, hu⟩ := upper n hn
  exact ⟨hint, hlow n hn, hu⟩

end TetrominoDeposition.Cell
