/-
Le Chen. T:sh-order, I12c. All sufficiently large caps preserve the price at the same
cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Slack
public import TetrominoDeposition.Sh.Witness.Integral
public import TetrominoDeposition.Sh.Witness.Meeting
public import TetrominoDeposition.Sh.Witness.Probes

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma gain_preserved (U : UprightPaths.{u}) (hq : d.Quiet) (h : d.Bounds K R)
    (hp : b ∈ d.data.prices d.o.2) (hL : 5*R+5 ≤ L) (c : Bool) :
    d.data.gain d.o.2 b c (some L) = d.data.gain d.o.2 b c none := by
  change min L (max (d.V b c - max (d.G b c) (d.total b - L)) 0) = max (d.V b c - d.G b c) 0
  have hR := h.2.1
  rw [max_eq_left (show d.total b - L ≤ d.G b c by
    linarith only [hL,hR,floor_bound U hq h b c])]
  have hh := (diff_bounds hq (near_bounds U hq (active hp) h) hp c).1
  unfold Datum.diff at hh
  exact min_eq_right (max_le (by linarith only [hL,hR,hh]) (by linarith only [hL,hR]))

lemma cap_eq (U : UprightPaths.{u}) (P : PriceUnits) (hq : d.Quiet)
    (h : d.Bounds K R) (hL : 5*R+5 ≤ L) : d.data.XL d.o.2 L = d.data.X d.o.2 := by
  refine setIntegral_congr_fun (measurable_prices P hq) ?_
  intro b hb
  unfold CutData.clipped
  split
  · rw [gain_preserved U hq h hb hL,gain_preserved U hq h hb hL]
    rfl
  next he =>
    have hn (c : Bool) : d.diff b c ≤ 0 :=
      le_of_not_gt fun hc => he ((forced U hq h hb hc).2.trans hL)
    rw [gains,max_eq_right (hn false),max_eq_right (hn true),add_zero]

lemma at_cut (U : UprightPaths.{u}) (P : PriceUnits) (hq : d.Quiet) (hp : d.Positive) :
    (d.data.prices d.o.2).Nonempty ∧ ∀ K R, d.Bounds K R → d.Slack (5*R+5) := by
  by_cases hx : 0 < d.data.X d.o.2
  · obtain ⟨b,hb,c,hc⟩ := positive_price P hq hx
    exact ⟨⟨b,hb⟩,fun _ _ h => (forced U hq h hb hc).1⟩
  unfold Datum.Positive at hp
  obtain ⟨he,hs⟩ := insertion_price hq (by linarith only [hp,hx])
  exact ⟨he,fun _ R h => hs R h.2.1 (near_bounds U hq (active he.choose_spec) h)⟩

end TetrominoDeposition.Sh.Upright.Witness
