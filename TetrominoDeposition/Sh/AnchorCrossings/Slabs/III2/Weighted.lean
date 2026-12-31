/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightSlabCostsProofWeighted.lean
for square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Inputs
public import TetrominoDeposition.Shells.Variables.Stay
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Plane

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

/-- A connection on a full axis. Its cost uses physical reward. -/
def Reach (X : AxisZ) (v : ℝ) (a b : Layer) (i j : ℤ) (K : ℝ) : Prop :=
  ∃ p : History, p.Across X none a b ∧ p.start = i ∧ p.finish = j ∧ cost v p ≤ K

lemma staying {X : AxisZ} (hX : RegularAxis X) {a b : Layer}
    (ha : IsLayer none a) (hb : IsLayer none b) (hab : a ≤ b) (x : ℤ) (w : ℝ) :
    Reach X w a b x x (w * (time b - time a)) := by
  obtain ⟨p, ⟨hp, hs, hf⟩, -⟩ := Variables.stay hX ha hb hab x w
  refine ⟨p, hp, hs, hf, ?_⟩
  rw [cost, History.duration, hp.2.1, hp.2.2]
  exact sub_le_self _ (by simp [pay])

lemma reach_join {X : AxisZ} {w K K' : ℝ} {a b c : Layer} {x y z : ℤ}
    (h : Reach X w a b x y K) (h' : Reach X w b c y z K') :
    Reach X w a c x z (K+K') := by
  obtain ⟨p,hp,hx,hy,hK⟩ := h
  obtain ⟨q,hq,hy',hz,hK'⟩ := h'
  obtain ⟨h₁,h₂⟩ := Diameter.splice_two (CuttingPlanarity.cutting X) hp hq (hy.trans hy'.symm)
  refine ⟨p.join q,h₁,hx,h₂.trans hz,?_⟩
  refine le_trans (le_of_eq ?_) (add_le_add hK hK')
  have hpay : pay (p.join q) = pay p + pay q := by
    simp [pay, History.join]
  rw [cost, cost, cost, hpay]
  simp only [History.duration,h₁.2.1,h₁.2.2,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  ring

end TetrominoDeposition.Sh.Crossing.Slab.III2.Plane
