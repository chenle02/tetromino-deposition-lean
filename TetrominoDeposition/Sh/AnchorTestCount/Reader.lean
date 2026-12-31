/- Le Chen. Square A4. Read the outgoing post-layer even when it carries a jump. Also uses
Inspect, Screen and PartsTarget. Adapted from Sh/CutMass/Packed/Pair.lean. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Closure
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

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

open Shells.Diameter
open Anchor.Probe (Entry)
open Pairs (play)
open Shells.CuttingPlanarity (cutting)

variable {d : Data} {n : Counts} {v K H W R r : ℝ} {S : Scales} {z : Point}
  {a b c : Layer} {i j : ℤ} {A : Sources}

open Shells.Free (cuts cuts_countable)

def rightFace (d : Data) (z : Point) (r : ℝ) := atLayer d (z.1+2*r) true

def PostCentre (S : Scales) (d : Data) (m : Counts) (v K r u₀ : ℝ) (y : ℤ)
    (A : Sources) (p : History) : Prop :=
  let l := atLayer d (u₀-2*r) false
  let h := atLayer d (u₀+2*r) true
  let R := K * S.W r
  let H := K * S.B r
  d.nearWinner m A H p ∧
  (∀ t ∈ Icc (u₀-8*r) (u₀+8*r), ∀ e, |(p.site (atLayer d t e) : ℝ) - y| ≤ R) ∧
  pay (p.restrict l h) - v * (4*r) ≤ H ∧
  ∀ t ∈ Icc u₀ (u₀+r), ∀ e, ∀ i : ℤ, |(i : ℝ) - y| ≤ 4*S.W r →
    Connect m v R H y l (atLayer d t e) (p.site l) i ∧
    Connect m v R H y (atLayer d t e) h i (p.site h)

def PostCandidate (S : Scales) (d : Data) (m : Counts) (v K r : ℝ) (z : Point) : Prop :=
  let c := atLayer d (z.1-2*r) false
  Inside d r z ∧ ∃ p q, PostCentre S d m v K r z.1 z.2 d.A p ∧
    PostCentre S d m v K r z.1 z.2 d.right q ∧
    (p.restrict (pre d.T) c).Apart (q.restrict (pre d.T) c) none

def checkRight (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) (n : Counts) : Prop :=
  let l := lo d z r
  let h := rightFace d z r
  ∀ t : cuts (z.1-d.T) r, ∀ i : ℤ, |(i:ℝ)-z.2| ≤ 4*S.W r →
    link v (K*S.W r) (K*S.B r) z.2 l (before t) (fun m => (play d k m).site l) (fun _ => i) n ∧
    link v (K*S.W r) (K*S.B r) z.2 (after t) h (fun _ => i) (fun m => (play d k m).site h) n

lemma checkRight_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) :
    MeasurableSet {n | checkRight S d v K r z k n} := by
  let _ := (cuts_countable (z.1-d.T) r).to_subtype
  have hs (a : Layer) : Measurable (fun n => (play d k n).site a) :=
    (read_site (pre d.T) (post 0) k (layer_const a)).comp axis_meas
  refine test_forall fun t => test_forall fun i => test_imp (test_const _) ?_
  exact (link_meas _ _ _ _ _ _ (hs _) measurable_const).inter
    (link_meas _ _ _ _ _ _ measurable_const (hs _))

lemma checkRight_iff {k : Script} (hn : regular n) (hr : 0 < r) (hz : Inside d r z) :
    checkRight S d v K r z k n ↔
      ∀ t ∈ Icc z.1 (z.1+r), ∀ e, ∀ i : ℤ, |(i:ℝ)-z.2| ≤ 4*S.W r →
        Connect n v (K*S.W r) (K*S.B r) z.2 (lo d z r) (atLayer d t e)
          ((play d k n).site (lo d z r)) i ∧
        Connect n v (K*S.W r) (K*S.B r) z.2 (atLayer d t e) (rightFace d z r)
          i ((play d k n).site (rightFace d z r)) := by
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

def postScreen (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) (n : Counts) : Prop :=
  slim d r (S.W r) K z k n ∧
  pay ((play d k n).restrict (lo d z r) (rightFace d z r)) - v*(4*r) ≤ K*S.B r ∧
  checkRight S d v K r z k n

lemma postScreen_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) :
    MeasurableSet {n | postScreen S d v K r z k n} := by
  have hh : Measurable (fun n => pay ((play d k n).restrict (lo d z r) (rightFace d z r)) - v*(4*r)) :=
    ((measurable_of_countable (fun t : ℕ => (t:ℝ))).comp
      ((cutCount_meas _ _ k.2).comp axis_meas)).sub_const _
  exact (window_meas d (z.1-8*r) (z.1+8*r) (fun x => ¬ |(x:ℝ)-z.2| ≤ K*S.W r) k).compl.inter
    ((measurableSet_le hh measurable_const).inter (checkRight_meas S d v K r z k))

lemma postScreen_iff {k : Script} (hn : regular n) (hr : 0 < r) (hz : Inside d r z)
    (hp : d.nearWinner n A (K*S.B r) (play d k n)) :
    postScreen S d v K r z k n ↔ PostCentre S d n v K r z.1 z.2 A (play d k n) := by
  rw [postScreen,slim_iff hn hp.1 hz,checkRight_iff hn hr hz]
  exact ⟨fun h => ⟨hp,h⟩,fun h => h.2⟩

def postPass (S : Scales) (d : Data) (v K r : ℝ) (z : Point) : Set Counts :=
  {n | ∃ i : Entry d.A, ∃ j : Entry d.right,
    Pairs.close d d.A (K*S.B r) i n ∧ Pairs.close d d.right (K*S.B r) j n ∧
    postScreen S d v K r z i.2 n ∧ postScreen S d v K r z j.2 n ∧
    Pairs.distinct d i.2 j.2 (fun _ => lo d z r) n}

lemma postPass_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) :
    MeasurableSet (postPass S d v K r z) := by
  refine test_exists fun i => test_exists fun j => ?_
  exact (Pairs.close_meas d d.A (K*S.B r) i).inter
    ((Pairs.close_meas d d.right (K*S.B r) j).inter
      ((postScreen_meas S d v K r z i.2).inter ((postScreen_meas S d v K r z j.2).inter
        (Pairs.distinct_meas d i.2 j.2 (layer_const (lo d z r))))))

lemma postPass_iff (hn : good n) (hr : 0 < r) (hz : Inside d r z) :
    n ∈ postPass S d v K r z ↔ PostCandidate S d n v K r z := by
  constructor
  · rintro ⟨i,j,hi₀,hj,h₁,h₂,h₃⟩
    have hp := checked hn hi₀
    have hq := checked hn hj
    exact ⟨hz,_,_,(postScreen_iff hn.1 hr hz hp).mp h₁,(postScreen_iff hn.1 hr hz hq).mp h₂,
      (Pairs.distinct_iff hn hp.1 hq.1).mp h₃⟩
  · rintro ⟨_,p,q,hp,hq,hs⟩
    obtain ⟨i,hi₀,rfl⟩ := (Pairs.near_iff hn _).mp hp.1
    obtain ⟨j,hj,rfl⟩ := (Pairs.near_iff hn _).mp hq.1
    exact ⟨i,j,hi₀,hj,(postScreen_iff hn.1 hr hz hp.1).mpr hp,(postScreen_iff hn.1 hr hz hq.1).mpr hq,
      (Pairs.distinct_iff hn hp.1.1 hq.1.1).mpr hs⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
