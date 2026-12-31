/-
Le Chen. Two spaced crossings force a successful list of near panels. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinMargins
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {X Y : AxisZ} {p q : History} {a t K H L h b x : ℝ} {m : ℕ}

lemma twin_within {T : ℝ} (ht : 0 < T) (hp : slab a T X p) :
    p.Within (before a) (before (a+T)) :=
  ⟨hp.2.1.le,Prod.Lex.toLex_le_toLex.mpr (.inl (lt_add_of_pos_right _ ht)),
    (Diameter.splice_before_lt_after _).le.trans_eq hp.2.2.symm⟩

lemma twin_apply (hK : 0 ≤ K) (hL : 0 < L) (hfit : TwinFit D K H h b x m t)
    (hP : TwinReady X a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (hQ : TwinReady Y a t D.v (K*D.W (m*t)) (H*D.B (m*t)) m)
    (he : ∀ z, ¬ Launch X (a+m*t) z) (hf : ∀ z, ¬ Launch Y (a+m*t) z)
    (hu : TwinControl X a t D.v (K*D.W (m*t)) (D.W t) (D.B t) L m)
    (hp : Spaced D.v a (a+m*t) (K*D.W (m*t)) (K*D.B (m*t)) (x*D.W (m*t)) X Y p q) :
    TwinHit D K (4*(K+L)) h b m a t (X,Y) := by
  obtain ⟨⟨ha,hc⟩,hs,⟨hd,hh⟩,hr,hw⟩ := hp
  have ht := hfit.pos
  have hm := hfit.panels
  have hT : 0 < (m:ℝ)*t := by positivity
  have hB := D.physical.pos _ ht
  have hW := Diameter.power_width_pos D.physical ht
  obtain ⟨hp',hs',_,_,hc'⟩ := twin_trim (v := D.v) hP.1 hT he ha
  obtain ⟨hq',hr',_,_,hh'⟩ := twin_trim (v := D.v) hQ.1 hT hf hd
  have hw' := twin_restrict_close hP.1 hQ.1 ha.1 hd.1 hw (.inl rfl) (.inl rfl)
    (twin_within hT ha) (twin_within hT hd)
  refine twin_record ht hm hW (by positivity : 0 < 4*(K+L))
    (mul_pos hfit.slack hB) hP hQ hp' hq' (hs'.symm ▸ hs) (hr'.symm ▸ hr)
    (hc'.trans_le hc) (hh'.trans_le hh) hfit.losses hw' hfit.start hfit.near ?_ ?_
  · exact twin_initial hK hW hfit.width hP.1 hp' (hs'.symm ▸ hs)
  · exact hu.bound hB hp' (hs'.symm ▸ hs) (hc'.trans_le (hc.trans hfit.height))

end TetrominoDeposition.Shells.Interior
