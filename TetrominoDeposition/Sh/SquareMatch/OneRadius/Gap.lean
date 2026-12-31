/- Le Chen. Separation of both incoming pairs by reconnecting the two prefixes. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Penalty
public import TetrominoDeposition.Shells.CuttingPlanarity.Reversal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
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

namespace Outside
variable (O : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
include O

lemma trade (ha : IsLayer none a) (ht : nearTime (8*r) a)
    (hb : IsLayer none b) (hu : nearTime (8*r) b) (hgap : 1/16*r ≤ time b - time a)
    (hd : |((q i).site a : ℝ) - (q J).site a| ≤ δ*S.W r)
    (z : ℝ) (hz : z ≤ 0 ∨ (i ≠ J ∧ time b < -(r/8) ∧ z ≤ ξ)) :
    tail v (q J) a + z*S.B r ≤ tail v (q i) a + (η+τ)*S.B r := by
  have hp := (O.wit.runs J).1
  have ho := O.onBox J ha ht
  have hq := section_of hp.1 (on_first hp.1) ho ho.2.1
  have hf : ((q J).restrict (q J).first a).Across s.axis none (first s.base) a :=
    ⟨hq.1.1,hp.2.1,rfl⟩
  have hi : s.offered J ((q J).restrict (q J).first a).start (c J) := by
    rw [hq.2.1,site_initial hp.1]
    exact (O.wit.runs J).2
  have lo := O.incoming hf hi ha hb ht hu ht hgap hgap
    (by rw [hq.2.2]; exact O.site J ha ht)
    (by simpa using mul_nonneg O.pos.2.2.2.1 O.pos.1.le)
    (by rwa [hq.2.2] : |((q i).site a : ℝ) - ((q J).restrict (q J).first a).finish| ≤ δ*S.W r)
    z hz
  have hi' := (O.cost_bounds J).2
  rw [full_cost hp.1 v a] at hi'
  unfold head at hi'
  linarith

lemma at_cut (hδ : 2 ≤ δ*S.W r) (J i : Bool) :
    tail v (q J) (after 0) ≤ tail v (q i) (after 0) + (η+τ)*S.B r := by
  have hr := O.pos.1
  have h := O.trade (J := J) (i := i) (after_layer _ _) (at_zero hr)
    (after_layer _ (r/2))
    (abs_le.mpr (show -(8*r) ≤ r/2 ∧ r/2 ≤ 8*r by constructor <;> linarith))
    (show 1/16*r ≤ r/2-0 by linarith)
    ((abs_sub _ _).trans (by linarith [O.wit.cut J,O.wit.cut i])) 0 (.inl le_rfl)
  simpa using h

lemma ordered (hX : RegularAxis s.axis) (ha : IsLayer none a)
    (ht : nearTime (8*r) a) (hn : time a < 0) : (q true).site a < (q false).site a := by
  by_contra! h
  have hle := (earlier (a := a) (b := after 0) hn).le
  have he (j : Bool) := section_of (O.wit.runs j).1.1 (O.onBox j ha ht)
    (O.onBox j (after_layer _ _) (at_zero O.pos.1)) hle
  obtain ⟨d,h₁,_,hd⟩ := crossing hX (he false).1 (he true).1
    (by rw [(he false).2.1,(he true).2.1]; exact h)
    (by rw [(he false).2.2,(he true).2.2,O.wit.left.1,O.wit.left.2]; decide)
  have hm : d ∈ Icc a (after 0) := h₁.2
  have ho (j : Bool) : (q j).On none d :=
    ⟨h₁.1,(O.onBox j ha ht).2.1.trans hm.1,
      hm.2.trans (O.onBox j (after_layer _ _) (at_zero O.pos.1)).2.2⟩
  rw [site_piece (O.wit.runs false).1.1.2.2.2.1 hm,
    site_piece (O.wit.runs true).1.1.2.2.2.1 hm] at hd
  exact O.wit.apart true false (by decide) d (time_mono hm.2) ⟨ho false,ho true,hd⟩

lemma gap (hX : RegularAxis s.axis) (hs : 2*τ+2*η ≤ ξ)
    (hτ : 0 ≤ τ) (hη : 0 < η) (hB : 0 < S.B r)
    (hx : -(3*r) ≤ x) (hx' : x ≤ -(r/2)) :
    δ*S.W r < ((q false).site (before x) : ℝ) - (q true).site (before x) := by
  have hr := O.pos.1
  have ht : nearTime (8*r) (before x) :=
    abs_le.mpr (show -(8*r) ≤ x ∧ x ≤ 8*r by constructor <;> linarith)
  have ht' : nearTime (8*r) (before (-(r/4))) :=
    abs_le.mpr (show -(8*r) ≤ -(r/4) ∧ -(r/4) ≤ 8*r by constructor <;> linarith)
  have hgap : 1/16*r ≤ -(r/4) - x := by linarith
  have hn := O.ordered hX (before_layer _ _) ht (show x < 0 by linarith)
  have hn' : ((q true).site (before x) : ℝ) < (q false).site (before x) := by exact_mod_cast hn
  by_contra! h
  have hdiff := (abs_of_pos (sub_pos.mpr hn')).le.trans h
  have hm := O.trade (J := true) (i := false) (before_layer _ _) ht (before_layer _ _) ht'
    hgap hdiff ξ (.inr ⟨by decide,show -(r/4) < -(r/8) by linarith,le_rfl⟩)
  rw [abs_sub_comm] at hdiff
  have hm' := O.trade (J := false) (i := true) (before_layer _ _) ht (before_layer _ _) ht'
    hgap hdiff ξ (.inr ⟨by decide,show -(r/4) < -(r/8) by linarith,le_rfl⟩)
  have hlt := mul_lt_mul_of_pos_right (show η+τ < ξ by linarith) hB
  linarith

end Outside

end TetrominoDeposition.Sh.SquareMatch.Join
