/- Le Chen. A4. Closed time band and the two inner spatial windows. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Old
public import TetrominoDeposition.Sh.CutMass.Packed.Escape
public import TetrominoDeposition.Sh.CutMass.Packed.Other
public import TetrominoDeposition.Sh.CutMass.Early.Reader
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (gain Segment)
open Shells.Count.Exc (Portion)
open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {d : Data} {v K r b h L : ℝ} {S : Scales} {z : Point}
  {A : Sources} {p q : History}

structure Change (S : Scales) (d : Data) (n m : Counts) (v K r b h L : ℝ) (z : Point) : Prop where
  old : good n
  new : good m
  hr : 0 < r
  hz : Inside d r z
  hb : b ≤ r/2
  hw : 2 ≤ S.W r
  hk : 10 ≤ K
  pos : 0 < K*S.B r
  hh : 200*(K*S.B r) ≤ h
  hl : h ≤ L
  add : Addition.Adds d.T z b (S.W r) n m
  control : Addition.Controls d.T z v b (S.W r) (100*(K*S.B r)) h L m

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma face {a : Layer} (ha : IsLayer none a) (ht : time a + d.T ∈ Icc z.1 (z.1+b)) :
    (∃ t ∈ Icc z.1 (z.1+r), ∃ e, a = atLayer d t e) ∧ a ≤ atLayer d (z.1+r) false := by
  obtain ⟨hx,hy⟩ := C.hz
  obtain ⟨ht₀,ht₁⟩ := ht
  have hr := C.hr
  have hb := C.hb
  obtain ⟨e,he⟩ := Pairs.age_face (d := d) ha (by unfold Pairs.age; constructor <;> linarith)
  refine ⟨⟨_,⟨ht₀,by linarith⟩,e,he.symm⟩,?_⟩
  have ht' : time a < time (atLayer d (z.1+r) false) := by
    rw [layer_time ⟨by linarith,by linarith⟩]
    linarith
  exact Prod.Lex.toLex_le_toLex.mpr (.inl ht')

lemma portion {w : Counts} (hp : Portion (axis w) (z.1-d.T) b p) :
    Span p.first p.last ∧ time p.first + d.T ∈ Icc z.1 (z.1+b) ∧
    time p.last + d.T ∈ Icc z.1 (z.1+b) := by
  have hl : z.1-d.T ≤ time p.first := Prod.Lex.monotone_fst _ _ hp.2.1
  have hu : time p.last ≤ z.1-d.T+b := Prod.Lex.monotone_fst _ _ hp.2.2
  have he : time p.first ≤ time p.last := Prod.Lex.monotone_fst _ _ hp.1.2.2.1
  have ht : time p.last + d.T ∈ Icc z.1 (z.1+b) := ⟨by linarith,by linarith⟩
  exact ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,
    (C.face hp.1.2.1 ht).2.trans (layer_on _ _ _).2.2⟩,⟨by linarith,by linarith⟩,ht⟩

lemma segment {R : ℝ} (hp : Shells.Common.Segment (z.1-d.T) b z.2 R (axis m) p) :
    Segment d.T z b R m p := by
  obtain ⟨hs,hl,hu⟩ := C.portion (p := p) (w := m) ⟨hp.1,hp.2.1,hp.2.2.1⟩
  exact ⟨⟨hp.1,rfl,rfl⟩,hs,hl.1,hu.2,hp.2.2.2⟩

lemma bounds (hc : AtCentre S d n v K r z.1 z.2 A q) :
    Exc.Bounds (axis n) (axis m) v (S.W r) L (z.1-d.T) b z.2 := by
  refine ⟨cutting _,cutting _,inclusion C.old.1 C.new.1 C.add.1,
    added C.old.1 C.new.1 C.add,C.hw,by linarith only [C.hh,C.hl,C.pos],?_,?_,?_⟩
  · intro p hp hd
    rw [History.displacement,Int.cast_sub] at hd
    exact C.control.2.2.2 p (C.segment hp) hd
  · exact fun p hp => C.control.2.1 p (C.segment hp)
  · intro p hp hi hj
    obtain ⟨hs,hl,hu⟩ := C.portion hp
    exact (old_segment (q := p) C.old C.hr C.hz hc ⟨hp.1,rfl,rfl⟩
      ⟨(C.face hs.1 hl).1,hi⟩ ⟨(C.face hs.2.1 hu).1,hj⟩).trans
        (by linarith only [C.hh,C.hl,C.pos])

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
