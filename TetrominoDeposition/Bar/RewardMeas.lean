/-
Le Chen. Proof of `BarRewardMeas` (Bar/HistoryTarget.lean) and, with `familyMeas_of`, of
`FamilyMeas` (Bar/SampleMeasTarget.lean).
A script fixes the tag and the move of every action and only the times are read from the axis, so
the reward of the history read from it does not depend on the axis. One-cell version:
`read_reward` (Shells/Diameter/ReadSite.lean).
-/
module

public import TetrominoDeposition.Bar.SampleMeas

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Bar

open Shells

universe u

theorem barRewardMeas : BarRewardMeas := by
  intro a b i
  simp only [historyReward, Diameter.readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, actionReward]
  exact measurable_const

theorem familyMeas : FamilyMeas.{u} := familyMeas_of barRewardMeas

end TetrominoDeposition.Bar
