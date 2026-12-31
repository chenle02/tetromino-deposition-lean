/- Le Chen. V.3. Two close paths force repeated midpoint tests. Book, Chapters 16 and 20.
Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Record
public import TetrominoDeposition.Sh.AnchorClose.Margins
public import TetrominoDeposition.Sh.AnchorClose.Variation
public import TetrominoDeposition.Sh.AnchorClose.ReadPair
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : World Ω)
  {X Y : AxisZ} {p q : History} {a t K H L h b x : ℝ} {m : ℕ}

lemma force_hit (hK : 0 ≤ K) (hL : 0 < L) (hfit : Fit D.S K H h b x m t)
    (hP : Ready X a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (hQ : Ready Y a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (he : ∀ z, ¬ Launch X (a+m*t) z) (hf : ∀ z, ¬ Launch Y (a+m*t) z)
    (hu : Control X a t D.v (K*D.W (m*t)) (D.W t) (D.B t) L m)
    (hp : SpacedPair D.v a (a+m*t) (K*D.W (m*t)) (K*D.B (m*t)) (x*D.W (m*t)) X Y p q) :
    Hit D K (4*(K+L)) h b m a t (X,Y) := by
  obtain ⟨⟨ha,hc⟩,hs,⟨hd,hh⟩,hr,hw⟩ := hp
  have ht := hfit.pos
  have hm := hfit.panels
  have hT : 0 < (m:ℝ)*t := by positivity
  have hB := D.physical.pos _ ht
  have hW := Diameter.power_width_pos D.physical ht
  obtain ⟨hp',hs',_,_,hc'⟩ := trim (v := D.v) hP.1 hT he ha
  obtain ⟨hq',hr',_,_,hh'⟩ := trim (v := D.v) hQ.1 hT hf hd
  have hw' := twin_restrict_close hP.1 hQ.1 ha.1 hd.1 hw (.inl rfl) (.inl rfl)
    (twin_within hT ha) (twin_within hT hd)
  refine record ht hm hW (by positivity : 0 < 4*(K+L))
    (mul_pos hfit.slack hB) hP hQ hp' hq' (hs'.symm ▸ hs) (hr'.symm ▸ hr)
    (hc'.trans_le hc) (hh'.trans_le hh) hfit.losses hw' hfit.start hfit.near ?_ ?_
  · exact twin_initial hK hW hfit.width hP.1 hp' (hs'.symm ▸ hs)
  · exact hu.bound hB hp' (hs'.symm ▸ hs) (hc'.trans_le (hc.trans hfit.height))

end TetrominoDeposition.Sh.SquareClose
