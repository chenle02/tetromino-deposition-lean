/-
Le Chen. The physical common-clock bonds and their limit. Book, Chapter 15. The constants
precede the space.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Comparison
public import TetrominoDeposition.Cell.RecentClocksClosure.Finite
public import TetrominoDeposition.Cell.RecentClocksClosure.Stationary

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Ages Graphical Endgame

universe u

theorem recentClocksSupply : RecentClocksSupply.{u} := by
  intro α hα a ha γ hγ age v B sc dir hratio
  obtain ⟨p, k, _, hp, hk, _, lower⟩ := hratio
  obtain ⟨C, M, hc, hm, cmp⟩ := Recent.comparison hα ha hγ age sc dir hp hk lower
  obtain ⟨⟨line, _, _, _, _, tests⟩, _, _, _, _, inputs⟩ := age
  refine ⟨C, M, hc, hm, ?_⟩
  intro Ω _ X hX
  have hcmp := cmp Ω X hX
  constructor
  · intro t r hr hrt i
    refine ⟨Recent.bond_integrable X _ i, Recent.bond_integrable X _ i, ?_⟩
    apply le_of_mul_le_mul_left _ X.d_pos
    exact (Recent.finite X line t r hrt i).trans_le
      (hcmp r hr _ (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hrt) X.pos.le))
  · intro ν hl hi
    obtain ⟨prob, _, _, coords, evolve⟩ := StationaryPhysicalProof.stationaryPhysical X hl hi
    have : IsProbabilityMeasure (physicalLaw X ν) := prob
    refine ⟨prob, ?_⟩
    intro r hr
    have law := (evolve r).1
    refine ⟨law, ?_⟩
    intro i
    exact ⟨(law.integrable_comp (coords (i+1)).1).sub (law.integrable_comp (coords i).1),
      (Recent.bond_integrable X (initialWindow r) i).comp_fst (physicalLaw X ν),
      Recent.stationary line (tests Ω X hX).1 (inputs Ω X hX).2.2 ha.1 hl hi r (hcmp r hr) i⟩

end TetrominoDeposition.Cell
