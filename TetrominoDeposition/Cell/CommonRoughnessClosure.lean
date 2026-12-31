/-
Le Chen. A single stationary profile for the line estimates and doubling. Book, Chapters 15
and 16.
-/
module

public import TetrominoDeposition.Cell.CommonRoughnessTarget
public import TetrominoDeposition.Cell.Bits
public import TetrominoDeposition.Cell.IncrementLowerClosure
public import TetrominoDeposition.Cell.StationaryRoughnessClosure

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical Ages

universe u

/-- Choose the sticky profile and its rescaling before introducing any
diagram. On one realization F15 gives the lower increment estimate and
F16 gives roughness with evolution on every fresh clock space. -/
theorem commonRoughness : CommonRoughness.{u} := by
  intro hstationary α hα
  obtain ⟨ν, hall⟩ := hstationary α hα
  let σ : Measure (Profile ℝ) := ν.map (fun Y i => Y i / Real.sqrt (α : ℝ))
  refine ⟨ν, σ, rfl, ?_, ?_⟩
  · intro Ω _ X hX
    obtain ⟨hlim, hinv, hphys⟩ := hall Ω X hX
    refine ⟨hlim, hinv, ?_, hphys⟩
    unfold physicalLaw Diagram.d
    rw [hX]
  · intro v hv hm hs hi
    obtain ⟨Ω, m, P, hp, N, M, hw⟩ := bits_exist.{u} α
    let X : Diagram Ω := ⟨α, hα, P, hp, N, M, hw⟩
    obtain ⟨hlim, hinv, _⟩ := hall Ω X rfl
    have hspeed : physicalSpeed X = v 0 :=
      congrFun (hv Ω X.law X.N X.B X.clocks) 0
    rw [← hspeed]
    exact stationaryRoughnessSupply X ν hlim hinv hm (incrementLowerSupply X hs hi)

end TetrominoDeposition.Cell
