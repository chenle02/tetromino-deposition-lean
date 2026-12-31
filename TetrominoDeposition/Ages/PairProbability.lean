/-
Le Chen. A positive probability of separation on one common record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PairPrice
public import TetrominoDeposition.Ages.WinnerTailGap
public import TetrominoDeposition.Ages.RecordExchange
public import TetrominoDeposition.Ages.LargeGain
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r D l ξ c C t L η M J : ℝ}

lemma pair_probability (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.Tails c C u r l D ξ) (hl : 0 < l) (hr : 0 ≤ r) (hD : 0 < D)
    (hw : 1 ≤ D/l) (hL : 1 ≤ L) (hJ : 1 ≤ J)
    (ht' : 1 ≤ t) (htail : 6*C*Real.exp (-c*t) ≤ η/16)
    (hR : L*(6*(4*t)+3) ≤ M) (hc : L*(6*(4*t)+3) ≤ M*(η/16))
    (hg : η/2 < X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω}) :
    η/4 ≤ X.law.real (X.pairEvent (1/(4*L)) M u r D (D/l)) := by
  let j : ℤ := ⌈(4*(4*t)+2)*(D/l)⌉
  have h₁ : 1 ≤ 6*(4*t)+3 := by linarith only [ht']
  have hM := (mul_pos (zero_lt_one.trans_le hL) (zero_lt_one.trans_le h₁)).trans_le hR
  obtain ⟨hj,hp,hm⟩ := price_pair (j := j) h hk r hl hD hL ht' hM hc hw rfl u
  have hf := (winner_gap_tail (j := j) h hk ht hl hr hD ht' hw rfl).trans htail
  have hbad := (measureReal_union_le _ _).trans (add_le_add hp hm)
  have hall := (measureReal_union_le _ _).trans (add_le_add hf hbad)
  let E := X.pairEvent (1/(4*L)) M u r D (D/l)
  have h' := (measureReal_union_le E _).trans (add_le_add le_rfl hall)
  have hle : X.law.real {ω | J*D/2 < X.tiltGain u r (L*l) ω} ≤
      X.law.real E + (η/16 + (η/16 + η/16)) := by
    refine le_trans ?_ h'
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hk.1] with ω hω hgain
    refine or_iff_not_imp_right.mpr fun hbad' => ?_
    simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_lt] at hbad'
    obtain ⟨⟨z,p,q,hz,hp',hq,hzp,hzq⟩,hp'',hm''⟩ := hbad'
    refine record_exchange h hω.1 hω.2 hl hL hD h₁ hR hj hz hp' hq hzp hzq ?_ hp'' hm''
    change J*D/2 < X.tiltGain u r (L*l) ω at hgain
    exact lt_of_le_of_lt (by linarith only [le_mul_of_one_le_left hD.le hJ]) hgain
  change η/4 ≤ X.law.real E
  linarith only [hg,hle,show 0 ≤ X.law.real E from measureReal_nonneg]

end Diagram

end TetrominoDeposition.Ages
