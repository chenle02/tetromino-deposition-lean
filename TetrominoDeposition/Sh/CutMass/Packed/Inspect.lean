/- Le Chen. A4. Countably many tests certify every connection to and from the insertion rectangle. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Window
public import TetrominoDeposition.Sh.CutMass.Packed.Pad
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

open Shells.Free (cuts cuts_countable)

def inspect (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) (n : Counts) : Prop :=
  let l := lo d z r
  let h := hi d z r
  ∀ t : cuts (z.1-d.T) r, ∀ i : ℤ, |(i:ℝ)-z.2| ≤ 4*S.W r →
    link v (K*S.W r) (K*S.B r) z.2 l (before t) (fun m => (play d k m).site l) (fun _ => i) n ∧
    link v (K*S.W r) (K*S.B r) z.2 (after t) h (fun _ => i) (fun m => (play d k m).site h) n

lemma inspect_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) :
    MeasurableSet {n | inspect S d v K r z k n} := by
  let _ := (cuts_countable (z.1-d.T) r).to_subtype
  have hs (a : Layer) : Measurable (fun n => (play d k n).site a) :=
    (read_site (pre d.T) (post 0) k (layer_const a)).comp axis_meas
  refine test_forall fun t => test_forall fun i => test_imp (test_const _) ?_
  exact (link_meas _ _ _ _ _ _ (hs _) measurable_const).inter
    (link_meas _ _ _ _ _ _ measurable_const (hs _))

lemma inspect_iff {k : Script} (hn : regular n) (hr : 0 < r) (hz : Inside d r z) :
    inspect S d v K r z k n ↔
      ∀ t ∈ Icc z.1 (z.1+r), ∀ e, ∀ i : ℤ, |(i:ℝ)-z.2| ≤ 4*S.W r →
        Connect n v (K*S.W r) (K*S.B r) z.2 (lo d z r) (atLayer d t e)
          ((play d k n).site (lo d z r)) i ∧
        Connect n v (K*S.W r) (K*S.B r) z.2 (atLayer d t e) (hi d z r)
          i ((play d k n).site (hi d z r)) := by
  obtain ⟨hx,hy⟩ := hz
  constructor
  · intro h t ht e i hi₀
    obtain ⟨hl,hu⟩ := ht
    have hw : time (atLayer d t e) ∈ Icc (z.1-d.T) (z.1-d.T+r) := by
      rw [layer_time ⟨by linarith,by linarith⟩]
      constructor <;> linarith
    have hc := (layer_on d t e).1
    exact ⟨pad_to hn hc hw fun s hs => (link_iff hn).mp (h ⟨s,hs⟩ i hi₀).1,
      pad_from hn hc hw fun s hs => (link_iff hn).mp (h ⟨s,hs⟩ i hi₀).2⟩
  · intro h t i hi₀
    obtain ⟨hl,hu⟩ := t.property.1
    have ht : (t : ℝ) + d.T ∈ Icc z.1 (z.1+r) := ⟨by linarith,by linarith⟩
    have ht' : (t : ℝ) + d.T ∈ Icc 0 (d.T : ℝ) := ⟨by linarith,by linarith⟩
    obtain ⟨e,he⟩ := faces (d := d) (c := before t) (.inl rfl) ht'
    obtain ⟨f,hf⟩ := faces (d := d) (c := after t) (.inr (.inl rfl)) ht'
    have ha := (h _ ht e i hi₀).1
    have hb := (h _ ht f i hi₀).2
    change atLayer d ((t : ℝ) + d.T) e = _ at he
    change atLayer d ((t : ℝ) + d.T) f = _ at hf
    rw [he] at ha
    rw [hf] at hb
    exact ⟨(link_iff hn).mpr ha,(link_iff hn).mpr hb⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
