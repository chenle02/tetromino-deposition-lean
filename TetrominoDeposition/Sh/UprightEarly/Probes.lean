/- Le Chen. I12b. Prefix probes adapted from CutMass.Early.Probes. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Scripts

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

namespace Pairs
open Diameter CuttingPlanarity
variable {d : Data} {m : Counts}

/-- For the separating test a probe strictly earlier than the queried
layer suffices whenever the last pair of sites was already in force. -/
def distinct (d : Data) (i j : Script) (c : Cell.AxisZ → Layer) (m : Counts) : Prop :=
  ∀ k : Diameter.Probe, let a := probe (pre d.H) (post 0) k (axis m)
    pre d.H ≤ a → a ≤ c (axis m) → (play d i m).site a ≠ (play d j m).site a

lemma distinct_meas (d : Data) (i j : Script) {c : Cell.AxisZ → Layer} (hc : LayerRead c) :
    MeasurableSet {m | distinct d i j c m} := by
  apply test_forall
  intro k
  have hr := probe_read (pre d.H) (post 0) k
  exact test_imp (((layer_const _).le hr).preimage axis_meas)
    (test_imp ((hr.le hc).preimage axis_meas)
      ((measurableSet_eq_fun ((read_site _ _ i hr).comp axis_meas)
        ((read_site _ _ j hr).comp axis_meas)).compl))

lemma distinct_iff {i j : Script} {c : Cell.AxisZ → Layer} (hm : good m)
    (hp : path m (pre d.H) (pre 0) (play d i m))
    (hq : path m (pre d.H) (pre 0) (play d j m)) :
    distinct d i j c m ↔
      ((play d i m).restrict (pre d.H) (c (axis m))).Apart
        ((play d j m).restrict (pre d.H) (c (axis m))) none := by
  have hi := (whole d).1
  have hj := (fullSpan d).2.1
  constructor
  · intro hn a ha
    have hw : a ∈ Icc (pre d.H) (c (axis m)) := ha.1.2
    obtain ⟨k,_,hl,hu,hp',hq'⟩ := probe_pair (axis_regular hm.1) hp.1 hq.1 hi hw.1 (post 0)
    apply hn k hl (hu.trans hw.2)
    rw [hp',hq',← site_piece hp.1.2.2.2.1 hw,← site_piece hq.1.2.2.2.1 hw]
    exact ha.2.2
  · intro hn k
    dsimp only
    intro hl hu he
    have hw : probe (pre d.H) (post 0) k (axis m) ∈ Icc (pre d.H) (c (axis m)) := ⟨hl,hu⟩
    have hk := probe_isLayer hi hj k (axis m)
    exact hn _ ⟨⟨hk,hw⟩,⟨hk,hw⟩,by
      rw [site_piece hp.1.2.2.2.1 hw,site_piece hq.1.2.2.2.1 hw]; exact he⟩

end Pairs

end TetrominoDeposition.Sh.Upright.Cuts
