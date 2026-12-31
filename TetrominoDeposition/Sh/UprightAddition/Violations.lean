/-
Le Chen. T:sh-order, I11c. Read both strict violations, including negative scores. Book,
Chapter 20. Adapts Shells.Common.PathViolation and PathRead.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Readers
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Transfers (freeSegment SegmentCode segment_site segment_last tight_segment)
open Graphical (test_exists)

variable {A : Payment} {u b y W v L : ℝ} {p q : History} {X : AxisZ}

def Violates (A : Payment) (v W L : ℝ) (p : History) : Prop :=
  L < score A v p ∨ W ≤ |(p.displacement:ℝ)| ∧ -4*L < score A v p

def Failure (A : Payment) (v W L u y b : ℝ) (X : AxisZ) : Prop :=
  ∃ p, Segment u b y (3*W) X p ∧ Violates A v W L p

lemma Violates.nonempty (h : Violates A v W L p) (hp : p.Valid X none)
    (hv : 0 ≤ v) (hW : 4 ≤ W) (hL : 0 < L) : p.steps ≠ [] := by
  intro hn
  rcases h with h|⟨h,_⟩
  · exact h.not_ge ((empty_score hp hv hn).trans hL.le)
  · have he : p.finish = p.start := by
      simp [History.finish,History.site,History.word,hn,Cell.tracedSites]
    rw [History.displacement,he,sub_self,Int.cast_zero,abs_zero] at h
    linarith

lemma Violates.mono (h : Violates A v W L p) (he : q.displacement = p.displacement)
    (hs : score A v p ≤ score A v q) : Violates A v W L q := by
  rcases h with h|⟨h,h'⟩
  · exact .inl (h.trans_le hs)
  · exact .inr ⟨by rwa [he],h'.trans_le hs⟩

lemma Violates.lower (h : Violates A v W L p) (hL : 0 < L) : -4*L ≤ score A v p := by
  rcases h with h|⟨_,h⟩
  · exact (show -4*L ≤ L by linarith).trans h.le
  · exact h.le

lemma violates_meas (A : Payment) (v W L : ℝ) (i : SegmentCode) :
    MeasurableSet {X | Violates A v W L (freeSegment i X)} := by
  have hd : Measurable (fun X => |((freeSegment i X).displacement:ℝ)|) :=
    (measurable_of_countable (fun z : ℤ => |((z - i.2.2.1 : ℤ):ℝ)|)).comp
      (segment_site i (segment_last i))
  have hs := segment_scored A i v
  exact (measurableSet_lt (measurable_const (a := L)) hs).union
    ((measurableSet_le (measurable_const (a := W)) hd).inter
      (measurableSet_lt (measurable_const (a := -4*L)) hs))

lemma failure_reads (A : Payment) {v W L u y b : ℝ} (hv : 0 ≤ v) (hW : 4 ≤ W) (hL : 0 < L) :
    ∃ E, Reads (Failure A v W L u y b) E := by
  refine ⟨{X | ∃ i, X ∈ segmentSet A v u (u+b) (3*W) (-4*L) y i ∧
      Violates A v W L (freeSegment i X)},?_,fun X hX => ?_⟩
  · exact test_exists fun i => (segmentSet_meas A v u (u+b) (3*W) (-4*L) y i).inter
      (violates_meas A v W L i)
  constructor
  · rintro ⟨i,hi,hh⟩
    obtain ⟨hp,ha,hb,hj,_⟩ := (segmentSet_iff hX).mp hi
    exact ⟨_,⟨hp,ha,hb,hj⟩,hh⟩
  · rintro ⟨p,hp,hb⟩
    obtain ⟨q,hq,ht,_,he,hs⟩ := trim A hp hv (hb.nonempty hp.1 hv hW hL)
    have hh := hb.mono he hs
    obtain ⟨i,rfl⟩ := tight_segment hX hq.1 ht
    exact ⟨i,(segmentSet_iff hX).mpr
      ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2,hh.lower hL⟩,hh⟩

end TetrominoDeposition.Sh.A3
