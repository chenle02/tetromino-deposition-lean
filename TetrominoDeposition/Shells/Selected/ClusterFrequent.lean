/-
Le Chen. Every long interval contains meetings with both extreme winners. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterUnion
public import TetrominoDeposition.Shells.Selected.ClusterControl
public import TetrominoDeposition.Shells.Selected.ClusterScale
public import TetrominoDeposition.Shells.Selected.ClusterDecay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

variable {Ω : Type*} [MeasurableSpace Ω]

theorem frequent (D : Data Ω) (hmiss : MissBound D)
    (hs : ∀ p κ : ℝ, 1 ≤ p → κ ∈ Ioo (0:ℝ) (1/2) → SmallInterval D.μ D.S p 1 κ) :
    Frequent D.law D.read D.S := by
  intro p κ hp hk
  obtain ⟨c,d,hc,hd,hm⟩ := hmiss
  obtain ⟨δ,C,hδ,hC,hw⟩ := hs p κ hp hk
  let θ := min κ δ / 4
  have hθ : 0 < θ := div_pos (lt_min hk.1 hδ) (by norm_num)
  have hk' : 2*θ < κ := by
    unfold θ
    linarith only [hk.1,min_le_left κ δ]
  have hδ' : 2*θ < δ := by
    unfold θ
    linarith only [hδ,min_le_right κ δ]
  obtain ⟨r₀,hm'⟩ := eventually_atTop.mp hm
  have ht := tendsto_rpow_atTop (by linarith only [hk.2] : 0 < 1-κ)
  have he := Cluster.controlled D hp hk (show 0 < θ/4 from div_pos hθ (by norm_num))
  refine ⟨θ,θ/2,81+C,hθ,half_pos hθ,by linarith only [hC],?_⟩
  filter_upwards [Cluster.scheme hθ hk' hδ' hc hd,he,hw,eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop r₀),ht.eventually (eventually_ge_atTop D.S.t₀)]
    with T hplan hcontrol hdiam hT hr₀ hs₀
  intro m hm site hsite offer
  obtain ⟨N,n,r,h⟩ := hplan
  have hT₀ := zero_lt_one.trans_le hT
  have hB := D.physical.pos _ (zero_lt_one.trans_le (D.physical.t₀_ge.trans hs₀))
  have hcost := hcontrol m site hsite offer
  have hwide := Cluster.narrow D (hdiam 0 m (.free site) hsite).2 offer
  have hmiss' := hm' r (hr₀.trans h.duration) n h.panels T
  refine le_trans (Cluster.union D hB.le h.panels h.pos h.fill h.fit
    (h.duration.trans h.panel_piece) (h.pay D.physical hT₀ hc (hs₀.trans h.duration))
    (h.wide D.physical hT hθ (hs₀.trans h.duration)) hcost hwide
    (z := Real.exp (-c*n)) ?_) (h.total hT hθ hk' hδ' hc hC)
  intro a ha ht' right
  exact hmiss' a hT₀ ha ht' m hm site offer right

end TetrominoDeposition.Shells.Selected
