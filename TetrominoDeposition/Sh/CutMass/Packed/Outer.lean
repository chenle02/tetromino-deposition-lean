/- Le Chen. A4. The two surviving outer pieces of a candidate.
All gains below are in square anchor units. -/
module

public import TetrominoDeposition.Sh.CutMass.InputsTarget
public import TetrominoDeposition.Sh.CutMass.Site.Band
public import TetrominoDeposition.Sh.CutMass.Site.Splice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain)

variable {d : Data} {n : Counts} {A : Sources} {a b c : Layer} {p q : History}
  {v K r : ℝ} {S : Scales} {z : Point}

def lo (d : Data) (z : Point) (r : ℝ) := atLayer d (z.1-2*r) false
def hi (d : Data) (z : Point) (r : ℝ) := atLayer d (z.1+2*r) false

def value (n : Counts) (d : Data) (v : ℝ) (A : Sources) :=
  Vacancy.maximum n d.T A - v * (time (post 0) - time (pre d.T))

lemma gain_eq (hp : path n a b p) (v : ℝ) :
    gain v p = pay p - v*(time b - time a) := by
  rw [gain,hp.2.1,hp.2.2]

lemma gain_join (hp : path n a b p) (hq : path n b c q) (v : ℝ) :
    gain v (p.join q) = gain v p + gain v q := by
  rw [gain_eq hp,gain_eq hq,gain,pay_join]
  change pay p + pay q - v * (time q.last - time p.first) = _
  rw [hp.2.1,hq.2.2]
  ring

lemma top_bound (hn : good n) (hp : path n (pre d.T) (post 0) p)
    {i : Fin A.size} (hs : p.start = A.site i) (v : ℝ) :
    A.offer i + gain v p ≤ value n d v A := by
  have hh : A.offer i + pay p ≤ Vacancy.maximum n d.T A :=
    (Site.maximum_eq hn A d.T).2 ⟨_,hp,i,hs,rfl⟩
  rw [value,gain_eq hp,← add_sub_assoc]
  linarith only [hh]

lemma layer_time {t : ℝ} (ht : t ∈ Icc 0 (d.T : ℝ)) (e : Bool) :
    time (atLayer d t e) = t - d.T := by
  have he := Real.toNNReal_le_iff_le_coe.mpr ht.2
  cases e <;> change -((d.T - t.toNNReal : Time) : ℝ) = _ <;>
    rw [NNReal.coe_sub he,Real.coe_toNNReal _ ht.1] <;> ring

lemma room (hr : 0 < r) (hz : Inside d r z) :
    pre d.T ≤ lo d z r ∧ lo d z r ≤ hi d z r ∧ hi d z r ≤ post 0 ∧
    time (hi d z r) - time (lo d z r) = 4*r := by
  obtain ⟨hx,hy⟩ := hz
  refine ⟨(span_pre tsub_le_self).2.2.1,?_,(pre_le_post _).trans (post_zero _),?_⟩
  · exact (span_pre (tsub_le_tsub_left
      (Real.toNNReal_mono (show z.1-2*r ≤ z.1+2*r by linarith)) d.T)).2.2.1
  · rw [hi,lo,layer_time ⟨by linarith,by linarith⟩,layer_time ⟨by linarith,by linarith⟩]
    ring

lemma outer (hr : 0 < r) (hz : Inside d r z)
    (h : AtCentre S d n v K r z.1 z.2 A p) :
    let a := lo d z r
    let b := hi d z r
    let l := p.restrict (pre d.T) a
    let u := p.restrict b (post 0)
    path n (pre d.T) a l ∧ l.start = p.start ∧ l.finish = p.site a ∧
    path n b (post 0) u ∧ u.start = p.site b ∧
    ∃ i : Fin A.size, p.start = A.site i ∧
      value n d v A - 2*(K*S.B r) ≤ A.offer i + gain v l + gain v u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := room hr hz
  have ha : IsLayer none (lo d z r) := (span_instant _).1
  have hb : IsLayer none (hi d z r) := (span_instant _).1
  obtain ⟨hp,_,⟨i,hs,rfl⟩,_,he⟩ := h.1
  obtain ⟨hl,_,hl₁,hl₂,_⟩ := cut_path hp ha ⟨h₁,h₂.trans h₃⟩
  have hu := (cut_path hp hb ⟨h₁.trans h₂,h₃⟩).2.1
  refine ⟨hl,hl₂,hl₁,hu,rfl,i,hs,?_⟩
  rw [value,gain_eq hl,gain_eq hu]
  have hmid : pay (p.restrict (lo d z r) (hi d z r)) - v*(4*r) ≤ K*S.B r := h.2.2.1
  rw [← h₄] at hmid
  linarith only [hmid,he,Site.split_three hp ha hb h₁ h₂ h₃]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
