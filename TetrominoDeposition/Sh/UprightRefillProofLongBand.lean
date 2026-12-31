/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Test through the cut face and pull local control
back to every ordinary layer. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofTranslate
public import TetrominoDeposition.Sh.UprightRefillProofRounded

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.Moments (carry carry_site carry_restrict carry_on time_move)
open Shells.Variables (nearTime nearSite Visit)
open Films (Sees)
variable {d : Data} {S : Scales} {o : Cut} {m : Counts} {p : History}
  {J : Bool} {X : AxisZ} {r v L C D₀ δ ε : ℝ}

def pivot (d : Data) (z : ℤ × ℤ) := (d.H:ℝ) - z.1

structure Ready (d : Data) (S : Scales) (o : Cut) (r L : ℝ) : Prop where
  radius : 16 ≤ r
  width : 1 ≤ S.W r
  allowance : L ≤ S.B r
  start : 60*r ≤ o.1
  stop : o.1+60*r ≤ d.H
  height : (d.H:ℝ) ≤ d.n^(8:ℝ)
  tickets : ∀ J i, nearSite (d.n^(8:ℝ)) ((Box.listOf d J).site i-o.2)

lemma floor_error (o : Cut) : |((origin o).1:ℝ)-o.1| ≤ 1 :=
  abs_le.mpr ⟨by change -1 ≤ (⌊o.1⌋:ℝ)-o.1; linarith [Int.lt_floor_add_one o.1],
    by change (⌊o.1⌋:ℝ)-o.1 ≤ 1; linarith [Int.floor_le o.1]⟩

lemma near_pivot {a : Layer} {D : ℝ} (ha : band d o.1 D a) (h : D+1 ≤ 60*r) :
    nearTime (60*r) (moveLayer (pivot d (origin o)) a) := by
  unfold nearTime
  rw [time_move,pivot,show time a + ((d.H:ℝ) - (origin o).1) =
    age d a - (origin o).1 by unfold age; ring]
  exact (abs_sub_le _ o.1 _).trans ((add_le_add ha.2 (by rw [abs_sub_comm];exact floor_error o)).trans h)

lemma Ready.on_band (h : Ready d S o r L) (hp : path m (pre d.H) (pre 0) p)
    {a : Layer} (ha : band d o.1 (55*r) a) : p.On none a := by
  have t := abs_le.mp ha.2
  unfold age at t
  refine ⟨ha.1,?_,?_⟩
  · rw [hp.2.1]
    exact (Box.lt_time (by change -(d.H:ℝ) < time a; linarith [h.radius,h.start])).le
  · rw [hp.2.2]
    exact (Box.lt_time (by change time a < -(↑(0:Time):ℝ); rw [NNReal.coe_zero]; linarith [h.radius,h.stop])).le

def probe (d : Data) (o : Cut) := pre ((d.H:ℝ)-o.1).toNNReal

lemma Ready.probe_at (h : Ready d S o r L) : band d o.1 0 (probe d o) := by
  refine ⟨.inl rfl,?_⟩
  change |-(↑((d.H:ℝ)-o.1).toNNReal:ℝ)+d.H-o.1| ≤ 0
  rw [Real.coe_toNNReal _ (by linarith [h.stop,h.radius])]
  rw [abs_le]; constructor <;> linarith

def Checks (d : Data) (o : Cut) (v r w b δ ε : ℝ) (p : History) : Prop :=
  confined d p o.1 (55*r) o.2 w ∧
    ∀ a b', band d o.1 (55*r) a → band d o.1 (55*r) b' → a ≤ b' →
      |cost v (p.restrict a b')| ≤ b ∧
        (time b' - time a ≤ δ → |(p.site b':ℝ)-p.site a| ≤ ε)

lemma Ready.checks (h : Ready d S o r L) (hp : path m (pre d.H) (pre 0) p)
    (hc : Swaps.Controlled (carry (pivot d (origin o)) o.2 p) none v (60*r) (C*S.W r)
      (C*S.B r) (δ*r) (ε*S.W r)) :
    Checks d o v r (C*S.W r) (C*S.B r) (δ*r) (ε*S.W r) p := by
  have ht : 55*r + 1 ≤ 60*r := by linarith [h.radius]
  constructor
  · intro a ha
    have he := hc.1 _ (carry_on (h.on_band hp ha)) (near_pivot ha ht)
    rwa [nearSite,carry_site,Int.cast_sub] at he
  intro a b ha hb hab
  have he := hc.2 _ _ (carry_on (h.on_band hp ha)) (carry_on (h.on_band hp hb))
    (moveLayer_le.mpr hab) (near_pivot ha ht) (near_pivot hb ht)
  rw [Films.subprice,time_move,time_move,carry_site,carry_site,Int.cast_sub,
    Int.cast_sub,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at he
  exact he

end TetrominoDeposition.Sh.Upright.Refill
