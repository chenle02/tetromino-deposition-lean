/- Le Chen. A4. Read sites on closed age windows, including time zero and the free end. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Link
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

open Shells.Diameter
open Anchor.Probe (Entry)
open Pairs (play)
open Shells.CuttingPlanarity (cutting)

variable {d : Data} {n : Counts} {v K H W R r : ℝ} {S : Scales} {z : Point}
  {a b c : Layer} {i j : ℤ} {A : Sources}

variable {l u : ℝ} {k : Script}

lemma faces (hc : IsLayer none c) (ht : time c + d.T ∈ Icc 0 (d.T : ℝ)) :
    ∃ e, atLayer d (time c + d.T) e = c := by
  have he := layer_time (d := d) ht false
  have he' : -((d.T - (time c+d.T).toNNReal : Time) : ℝ) = time c :=
    he.trans (add_sub_cancel_right _ _)
  rcases hc with hb|ha|⟨h,_⟩
  · exact ⟨false,(congrArg Shells.before he').trans hb.symm⟩
  · exact ⟨true,(congrArg after he').trans ha.symm⟩
  · exact (h rfl).elim

def window (d : Data) (l u : ℝ) (f : ℤ → Prop) (k : Script) (n : Counts) : Prop :=
  ∃ j : Diameter.Probe, let c := probe (before (l-d.T)) (post 0) j (axis n)
    time c + d.T ∈ Icc l u ∧ f ((play d k n).site c)

lemma window_meas (d : Data) (l u : ℝ) (f : ℤ → Prop) (k : Script) :
    MeasurableSet {n | window d l u f k n} := by
  refine test_exists fun j => ?_
  have hm := probe_read (before (l-d.T)) (post 0) j
  exact (measurableSet_Icc.preimage ((hm.1.comp axis_meas).add_const _)).inter
    ((Set.to_countable {x | f x}).measurableSet.preimage
      ((read_site (pre d.T) (post 0) k hm).comp axis_meas))

lemma window_iff (hn : regular n) (hp : path n (pre d.T) (post 0) (play d k n))
    (hl : 0 ≤ l) (hu : u ≤ d.T) (f : ℤ → Prop) :
    window d l u f k n ↔ ∃ t ∈ Icc l u, ∃ e, f ((play d k n).site (atLayer d t e)) := by
  constructor
  · rintro ⟨j,ht,hf⟩
    have hc := probe_isLayer (a := before (l-d.T)) (b := post 0)
      (.inl rfl) (span_instant 0).2.1 j (axis n)
    obtain ⟨e,he⟩ := faces (d := d) hc ⟨hl.trans ht.1,ht.2.trans hu⟩
    exact ⟨_,ht,e,by rw [he]; exact hf⟩
  · rintro ⟨t,ht,e,hf⟩
    have he := layer_time (d := d) ⟨hl.trans ht.1,ht.2.trans hu⟩ e
    obtain ⟨j,_,ha,hb,hx,_⟩ := probe_pair (axis_regular hn) hp.1 hp.1 (.inl rfl)
      (Shells.Count.window_start (show l-d.T ≤ time (atLayer d t e) by linarith [ht.1])) (post 0)
    have h₁ : l-d.T ≤ time (probe (before (l-d.T)) (post 0) j (axis n)) :=
      Prod.Lex.monotone_fst _ _ ha
    have h₂ : time (probe (before (l-d.T)) (post 0) j (axis n)) ≤ time (atLayer d t e) :=
      Prod.Lex.monotone_fst _ _ hb
    refine ⟨j,⟨by linarith,by linarith [ht.2]⟩,?_⟩
    rw [hx]
    exact hf

def slim (d : Data) (r W K : ℝ) (z : Point) (k : Script) (n : Counts) : Prop :=
  ¬window d (z.1-8*r) (z.1+8*r) (fun x => ¬ |(x:ℝ)-z.2| ≤ K*W) k n

lemma slim_iff (hn : regular n) (hp : path n (pre d.T) (post 0) (play d k n))
    (hz : Inside d r z) : slim d r W K z k n ↔ Narrow d r W K z (play d k n) := by
  unfold slim Narrow
  rw [window_iff hn hp hz.1 hz.2]
  simp only [not_exists,not_and,not_not]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
