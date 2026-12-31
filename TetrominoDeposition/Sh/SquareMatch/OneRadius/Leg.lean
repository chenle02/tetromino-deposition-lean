/- Le Chen. Concatenation with prescribed sites and exact costs. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Common

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.CuttingPlanarity
open Shells.Variables (time_mono nearTime nearSite Visit earlier before_layer after_layer)
open scoped NNReal

variable {S : Scales} {v r D₀ ξ ξ' w τ R K L δ η W B h D : ℝ}
  {s : Board} {q : Bool → History} {c : Bool → ℝ} {p u : History}
  {X : AxisZ} {a b : Layer} {J i : Bool} {x y : ℝ}
open Shells.Variables (on_first on_last cut_cut join_endpoints)
open Refill (cost)

/-- An ordinary piece including the two prescribed endpoint sites. -/
structure Leg (X : AxisZ) (a b : Layer) (i j : ℤ) where
  path : History
  ends : Endpoints X none a b i j path

namespace Leg
variable {d : Layer} {l m n : ℤ} (p : Leg X a b l m) (q : Leg X b d m n)

def thenPath : Leg X a d l n :=
  ⟨p.path.join q.path,join_endpoints (cutting X) p.ends q.ends⟩

lemma price (v : ℝ) :
    cost v (p.thenPath q).path = cost v p.path + cost v q.path := stitch_cost p.ends.1 q.ends.1 v

lemma left {u : Layer} (h : u ≤ b) : (p.thenPath q).path.site u = p.path.site u :=
  join_left p.ends.1.1 q.ends.1.1 (p.ends.1.2.2.trans q.ends.1.2.1.symm)
    (h.trans p.ends.1.2.2.symm.le)

lemma right {u : Layer} (h : b ≤ u) : (p.thenPath q).path.site u = q.path.site u :=
  join_right p.ends.1.1 q.ends.1.1 (p.ends.1.2.2.trans q.ends.1.2.1.symm)
    (p.ends.2.2.trans q.ends.2.1.symm) (q.ends.1.2.1.le.trans h)

lemma start : p.path.site a = l := by
  exact (congrArg p.path.site p.ends.1.2.1.symm).trans ((site_initial p.ends.1.1).trans p.ends.2.1)

lemma finish : p.path.site b = m := by
  exact (congrArg p.path.site p.ends.1.2.2.symm).trans p.ends.2.2

lemma active {u : Layer} (h : IsLayer none u) (ha : a ≤ u) (hb : u ≤ b) :
    p.path.On none u := ⟨h,p.ends.1.2.1.le.trans ha,hb.trans p.ends.1.2.2.symm.le⟩

end Leg

end TetrominoDeposition.Sh.SquareMatch.Join
