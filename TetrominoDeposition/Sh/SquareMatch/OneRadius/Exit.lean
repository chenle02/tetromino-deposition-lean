/- Le Chen. Lower prices when entering a prescribed line and when leaving it. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Between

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

namespace Outside
variable (O : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c)
include O

lemma enter (hp : p.Across s.axis none (first s.base) a) (ho : s.offered J p.start x)
    (hn : nearTime (8*r) a) (ht : |-(2*r) - time a| ≤ δ*r)
    (hs : nearSite (K*S.W r) p.finish)
    (he : |((q i).site (before (-(2*r))) : ℝ) - p.finish| ≤ δ*S.W r)
    (hB : 0 < S.B r) (κ : ℝ) :
    classCost s v J - κ +
        (leadAt S v r κ s q c i (-(2*r)) + (if i = J then 0 else ξ) - (η+τ))*S.B r ≤
      cost v p - x := by
  have hr := O.pos.1
  have hle := (abs_le.mp ht).1
  have hδ := mul_le_mul_of_nonneg_right O.pos.2.2.2.2 hr.le
  have hw := O.incoming hp ho (before_layer _ (-(2*r))) (before_layer _ (-r))
    (abs_le.mpr (show -(8*r) ≤ -(2*r) ∧ -(2*r) ≤ 8*r by constructor <;> linarith))
    (abs_le.mpr (show -(8*r) ≤ -r ∧ -r ≤ 8*r by constructor <;> linarith))
    hn (show 1/16*r ≤ -r - -(2*r) by linarith)
    (show 1/16*r ≤ -r - time a by linarith) hs ht he
    (if i = J then 0 else ξ) (by
      split
      · exact .inl le_rfl
      · exact .inr ⟨by assumption, show -r < -(r/8) by linarith,le_rfl⟩)
  have h := (O.cost_bounds i).2
  rw [full_cost (O.wit.runs i).1.1 v (before (-(2*r)))] at h
  linarith [lead_eq (s := s) (q := q) (c := c) (v := v) hB κ i (-(2*r))]

lemma leave (hp : p.Across s.axis none a (last s.base))
    (hn : nearTime (8*r) a) (ht : |2*r - time a| ≤ δ*r)
    (hs : nearSite (K*S.W r) p.start)
    (he : |((q true).site (before (2*r)) : ℝ) - p.start| ≤ δ*S.W r)
    (hB : 0 < S.B r) (κ : ℝ) :
    κ + (aft v (S.B r) κ (q true) (2*r) - (η+τ))*S.B r ≤ cost v p := by
  have hr := O.pos.1
  have hle := (abs_le.mp ht).2
  have hδ := mul_le_mul_of_nonneg_right O.pos.2.2.2.2 hr.le
  have hn₁ : nearTime (8*r) (before r) :=
    abs_le.mpr (show -(8*r) ≤ r ∧ r ≤ 8*r by constructor <;> linarith)
  have hn₂ : nearTime (8*r) (before (2*r)) :=
    abs_le.mpr (show -(8*r) ≤ 2*r ∧ 2*r ≤ 8*r by constructor <;> linarith)
  have q₁ := O.onBox true (before_layer _ _) hn₁
  have q₂ := O.onBox true (before_layer _ _) hn₂
  have h₁ := O.site true (before_layer _ _) hn₁
  have h₂ := O.site true (before_layer _ _) hn₂
  have hw := (O.wit.runs true).1
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hab : before r ≤ before (2*r) := Interior.cyl_before (by linarith)
  have hd := O.pos.2.2.2.1
  obtain ⟨u,hu,hc⟩ := connect_near O.conn
    ⟨q₁.1,q₂.1,hn₁,hn₂,show 1/16*r ≤ 2*r-r by linarith,h₁,h₂⟩
    ⟨q₁.1,ha,hn₁,hn,show 1/16*r ≤ time a-r by linarith,h₁,hs⟩
    (by simpa using mul_nonneg hd hr.le) ht (by simpa using mul_nonneg hd O.pos.2.1) he
    (section_of hw.1 q₁ q₂ hab)
  have hq := section_of hw.1 (on_first hw.1) q₁ q₁.2.1
  have e' := hq.2.2.trans hu.2.1.symm
  have hj := stitch hq.1 hu.1 e'
  have hj' := stitch hj hp ((finish_stitch hq.1 hu.1 e').trans hu.2.2)
  have hu' : s.Runs true ((((q true).restrict (q true).first (before r)).join u).join p)
      (c true) := by
    refine ⟨⟨hj'.1,hj'.2.1.trans hw.2.1,hj'.2.2⟩,?_⟩
    change s.offered true ((q true).site (q true).first) (c true)
    rw [site_initial hw.1]
    exact (O.wit.runs true).2
  have hlow := sub_nonneg.mpr (Board.runs_best O.orig.good hu')
  rw [← excess O.orig.good hu'.1 true _ v,stitch_cost hj hp,stitch_cost hq.1 hu.1] at hlow
  have hhigh := (O.cost_bounds true).2
  rw [full_cost hw.1 v (before (2*r)),head_split hw.1 q₁ q₂ hab,head] at hhigh
  linarith [aft_eq (v := v) (p := q true) hB κ (2*r)]

end Outside

end TetrominoDeposition.Sh.SquareMatch.Join
