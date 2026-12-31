/- Le Chen. A4. Test the geometry and the middle payment for a fixed script. See also
Shells/Count/ReadReward. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Inspect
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

def cutCount (a b : Layer) (l : List Action) (X : Cell.AxisZ) : ℕ :=
  ((l.map (readDecision X)).filter (fun d => decide (a < d.post ∧ d.post ≤ b))).length

lemma cutCount_meas (a b : Layer) (l : List Action) : Measurable (cutCount a b l) := by
  induction l with
  | nil => exact measurable_const
  | cons x l ih =>
    have hc := ((layer_const a).lt (read_post x)).inter ((read_post x).le (layer_const b))
    have h : cutCount a b (x::l) = fun X =>
        if a < (readDecision X x).post ∧ (readDecision X x).post ≤ b then
          cutCount a b l X + 1 else cutCount a b l X := by
      funext X
      simp only [cutCount,List.map_cons,List.filter_cons,decide_eq_true_eq]
      split <;> rfl
    rw [h]
    exact Measurable.ite hc (ih.add_const _) ih

def screen (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) (n : Counts) : Prop :=
  slim d r (S.W r) K z k n ∧
  pay ((play d k n).restrict (lo d z r) (hi d z r)) - v*(4*r) ≤ K*S.B r ∧
  inspect S d v K r z k n

lemma screen_meas (S : Scales) (d : Data) (v K r : ℝ) (z : Point) (k : Script) :
    MeasurableSet {n | screen S d v K r z k n} := by
  have hh : Measurable (fun n => pay ((play d k n).restrict (lo d z r) (hi d z r)) - v*(4*r)) :=
    ((measurable_of_countable (fun t : ℕ => (t:ℝ))).comp
      ((cutCount_meas _ _ k.2).comp axis_meas)).sub_const _
  exact (window_meas d (z.1-8*r) (z.1+8*r) (fun x => ¬ |(x:ℝ)-z.2| ≤ K*S.W r) k).compl.inter
    ((measurableSet_le hh measurable_const).inter (inspect_meas S d v K r z k))

lemma screen_iff {k : Script} (hn : regular n) (hr : 0 < r) (hz : Inside d r z)
    (hp : d.nearWinner n A (K*S.B r) (play d k n)) :
    screen S d v K r z k n ↔ AtCentre S d n v K r z.1 z.2 A (play d k n) := by
  rw [screen,slim_iff hn hp.1 hz,inspect_iff hn hr hz]
  exact ⟨fun h => ⟨hp,h⟩,fun h => h.2⟩

lemma checked {h : ℝ} {k : Entry A} (hn : good n) (hc : Pairs.close d A h k n) :
    d.nearWinner n A h (play d k.2 n) :=
  (Pairs.near_iff hn _).mpr ⟨k,hc,rfl⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
