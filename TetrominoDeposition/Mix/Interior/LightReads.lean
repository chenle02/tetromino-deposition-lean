/-
Le Chen. Proof: the event of light weights on a band is read from the
clocks. The vertices are read at the indexed arrivals and the weights are rounded up to
rationals. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Interior.Flow
public import TetrominoDeposition.Shells.Interior.CertBox
import TetrominoDeposition.Shells.Interior.BandLabels
public import TetrominoDeposition.Shells.Diameter.ReadProbe
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Cell (AxisZ)
open Shells
open Shells.Interior
open Shells.Diameter (Probe probe probe_read read_site Script occurrence_of_launch)
open Graphical (test_exists test_forall test_imp)

variable {a b v d : ℝ} {J : Set ℤ} {X : AxisZ} {k : ℕ}

/-- The code names a face or one side of an arrival in the box. -/
def IsNode (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Probe → Prop
  | .inl _ => True
  | .inr (_, j) => (j.active X ∧ j.stamp X ∈ Icc a b) ∧ j.tag.1 ∈ J

lemma isNode_meas (a b : ℝ) (J : Set ℤ) (j : Probe) : MeasurableSet {X | IsNode a b J X j} := by
  rcases j with s | ⟨s, j⟩
  · exact MeasurableSet.const True
  · exact (j.active_meas.inter (j.stamp_meas measurableSet_Icc)).inter (MeasurableSet.const _)

lemma vertex_iff (hX : RegularAxis X) {c : Layer} {i : ℤ} : Vertex a b J X c i ↔
    i ∈ J ∧ ∃ j : Probe, IsNode a b J X j ∧ probe (before a) (after b) j X = c := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (rfl | rfl | ⟨t, ht, z, hz, e, hl, hc⟩)
    · exact ⟨.inl false, trivial, rfl⟩
    · exact ⟨.inl true, trivial, rfl⟩
    · obtain ⟨j, hj, rfl, hg⟩ := occurrence_of_launch hX hl
      have hz' : j.tag.1 ∈ J := by rw [hg]; exact hz
      rcases hc with rfl | rfl
      · exact ⟨.inr (false, j), ⟨⟨hj, ht⟩, hz'⟩, rfl⟩
      · exact ⟨.inr (true, j), ⟨⟨hj, ht⟩, hz'⟩, rfl⟩
  · rintro ⟨s | ⟨s, j⟩, hj, rfl⟩
    · cases s
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · have hl := j.launch hX hj.1.1
      refine .inr (.inr ⟨_, hj.1.2, j.tag.1, hj.2, j.tag.2, hl, ?_⟩)
      cases s
      · exact .inl rfl
      · exact .inr rfl

/-- Finitely many coded vertices with rational weights. -/
abbrev Weights := (n : ℕ) × (Fin n → Probe × ℤ × ℚ)

/-- What the script i collects from the weights l. -/
def collected (a b : ℝ) (l : Weights) (i : Script) (X : AxisZ) : ℝ :=
  ∑ j, if (scriptBand a b i X).site (probe (before a) (after b) (l.2 j).1 X) = (l.2 j).2.1
    then ((l.2 j).2.2 : ℝ) else 0

lemma collected_meas (a b : ℝ) (l : Weights) (i : Script) : Measurable (collected a b l i) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h := read_site (before a) (after b) i (probe_read (before a) (after b) (l.2 j).1)
  exact Measurable.ite (h (measurableSet_singleton (l.2 j).2.1)) measurable_const measurable_const

/-- The weights l show that the band is light. -/
def lightSet (a b v d : ℝ) (J : Set ℤ) (k : ℕ) (l : Weights) : Set AxisZ :=
  {X | (∀ j, IsNode a b J X (l.2 j).1) ∧
    ((∀ j, (l.2 j).2.1 ∈ J ∧ (0:ℝ) ≤ (l.2 j).2.2) ∧ (∑ j, ((l.2 j).2.2 : ℝ)) < k) ∧
      ∀ i : Script, X ∈ boxSet v a b d J i → 1 ≤ collected a b l i X}

theorem light_reads (a b v d : ℝ) (J : Set ℤ) (k : ℕ) :
    ∃ E, Reads (fun X => Light a b v d J X k) E := by
  refine ⟨{X | ∃ l, X ∈ lightSet a b v d J k l}, test_exists fun l => ?_, fun X hX => ?_⟩
  · exact (test_forall fun j => isNode_meas a b J _).inter ((MeasurableSet.const _).inter
      (test_forall fun i => test_imp (boxSet_meas _ _ _ _ _ _)
        (measurableSet_le measurable_const (collected_meas a b l i))))
  constructor
  · rintro ⟨l, hn, ⟨hw, hk⟩, hc⟩
    refine ⟨l.1, fun j => probe (before a) (after b) (l.2 j).1 X, fun j => (l.2 j).2.1,
      fun j => (l.2 j).2.2, fun j => ⟨(vertex_iff hX).2 ⟨(hw j).1, _, hn j, rfl⟩, (hw j).2⟩, hk,
      fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := (boxCrossing_iff hX).1 hp
    exact hc i hi
  · rintro ⟨n, c, i, w, hv, hk, hc⟩
    choose hi r hr he using fun j => (vertex_iff hX).1 (hv j).1
    obtain ⟨q, hq, hs⟩ := round_weights w hk
    refine ⟨⟨n, fun j => (r j, i j, q j)⟩, hr, ⟨fun j => ⟨hi j, (hv j).2.trans (hq j)⟩, hs⟩,
      fun e he' => ?_⟩
    refine (hc _ (boxSet_sound hX he')).trans (Finset.sum_le_sum fun j _ => ?_)
    change _ ≤ if (scriptBand a b e X).site (probe (before a) (after b) (r j) X) = i j
      then (q j : ℝ) else 0
    rw [he j]
    split
    · exact hq j
    · exact le_rfl

end TetrominoDeposition.Mix.Interior
