/- Le Chen. I4b, following SQ1 Q5d (b). Long runs imply a row. Adapted from
Ages/GapBuildRow. Adapted from Sh/Decay/Runs/Closure.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Mesh
public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Pick
public import TetrominoDeposition.Sh.UprightSecants.Decay.Runs.Choose

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical Ages.Diagram

open TetrominoDeposition.Sh.UprightSecants.Decay.Dyadic

variable {L B h : Time → ℝ} {ν : Measure (Profile ℝ)} {T : ℕ → Time}
  {t : Time} {δ b : ℝ} {n : ℕ}

private lemma build_row (G : Data B h ν) (ht : HitList L B h T) (hl : LongLists h T) :
    Nonempty (Row L B h ν) := by
  refine gap_choose G ht ?_
  intro A hA ε he P
  have hD := G.hD
  obtain ⟨J,δ,hd,hm⟩ := gap_mesh (by positivity : 0 < 1+2*G.D) hA he
  obtain ⟨j,n,b,hj,hb,h₁,h₂,hw,hu,hn,hp,he',hd'⟩ := gap_pick_profile G ht hl J hd P
  refine ⟨j,n,hj,hw,hu,?_⟩
  have ha := hm G.pinned hb h₁ h₂ hw hu hn hp he' hd'
  rw [G.WH (ht.one j)] at ha
  exact ha

theorem runs.{u} : Runs.{u} := by
  intro _ g L ν cap B h hs T ht hl
  obtain ⟨G⟩ := of_scales hs
  exact build_row G ht hl

end TetrominoDeposition.Sh.UprightSecants.Decay
