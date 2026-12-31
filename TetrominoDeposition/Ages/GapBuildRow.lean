/-
Le Chen. Individual site control along arbitrarily long lists of comparable slopes. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapChoose
public import TetrominoDeposition.Ages.GapPickProfile
public import TetrominoDeposition.Ages.GapMesh
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

lemma gap_build_row (G : X.GapSetup ν cap) (ht : X.HitList cap T) (hl : X.LongLists cap T) :
    Nonempty (X.GapRow ν cap) := by
  refine gap_choose G ht ?_
  intro A hA ε he P
  have hD := G.hD
  obtain ⟨J,δ,hd,hm⟩ := gap_mesh.{v} (by positivity : 0 < 1+2*G.D) hA he
  obtain ⟨j,n,b,hj,hb,h₁,h₂,hw,hu,hn,hp,he',hd'⟩ := gap_pick_profile G ht hl J hd P
  refine ⟨j,n,hj,hw,hu,?_⟩
  have ha := hm G.limit G.inv hb h₁ h₂ hw hu hn hp he' hd'
  rw [G.WH (ht.one j)] at ha
  exact ha

end Diagram

end TetrominoDeposition.Ages
