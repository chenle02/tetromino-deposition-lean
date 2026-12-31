/- Le Chen. A prefix continuing along the other witness must pay for the wrong class. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Costs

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

lemma wrong (hp : s.Runs J p x) (hi : i ≠ J)
    (he : ∀ d, (q i).On none d → -(r/8) ≤ time d → time d ≤ 0 → p.site d = (q i).site d) :
    s.best J - (x + pay p) > ξ*S.B r := by
  by_contra! hr
  have h₀ := at_zero O.pos.1
  have hv := O.onBox i (after_layer _ _) h₀
  have hcut : Visit p none (8*r) (K*S.W r) := by
    refine ⟨_,on_box (s := s) hp.1 O.orig.room.1 O.orig.room.2.1 (after_layer _ _) h₀,h₀,?_⟩
    rw [he _ hv (neg_nonpos.mpr (div_pos O.pos.1 (by norm_num : (0:ℝ) < 8)).le) le_rfl]
    exact O.wit.range i _ hv h₀
  have hl := O.orig.long hp O.pos.1 (sub_le_comm.mpr (hr.trans
    (by simpa using mul_le_mul_of_nonneg_right O.small.2 O.pos.2.2.1))) hcut O.long
  have ht : s.Tame J (ξ*S.B r) (8*r) (D₀*S.W r) p :=
    ⟨_,hp,sub_le_comm.mpr hr,fun d hd h =>
      le_trans (hl.1 d hd h) (mul_le_mul_of_nonneg_right O.radii.2 O.pos.2.1)⟩
  obtain ⟨d,⟨_,hd,hsite⟩,h₁,h₂⟩ := (O.orig.meets J p (q J)).1 ht (O.tame J)
    (-(r/8)) (by linarith [O.pos.1]) (by linarith [O.pos.1])
  have hu : time d ≤ 0 := by linarith [O.pos.1]
  have hd' := O.onBox i hd.1 (abs_le.mpr ⟨by linarith [O.pos.1],by linarith [O.pos.1]⟩)
  exact O.wit.apart i J hi d hu ⟨hd,hd',hsite.symm.trans (he d hd' h₁ hu)⟩

lemma conclude (hu : u.Across s.axis none (first s.base) a) (ho : s.offered J u.start x)
    (hb : (q i).On none b) (hp : Endpoints s.axis none a b u.finish ((q i).site b) p)
    (z : ℝ) (hz : z ≤ 0 ∨ (i ≠ J ∧ time b < -(r/8) ∧ z ≤ ξ)) :
    classCost s v J + z*S.B r ≤ cost v u - x + cost v p + tail v (q i) b := by
  have hq := (O.wit.runs i).1
  have hs := section_of hq.1 hb (on_last hq.1) hb.2.2
  have hm := stitch hu hp.1 hp.2.1.symm
  have ee := (finish_stitch hu hp.1 hp.2.1.symm).trans (hp.2.2.trans hs.2.1.symm)
  have hf₀ := stitch hm hs.1 ee
  have hf : ((u.join p).join ((q i).restrict b (q i).last)).Across s.axis none
      (first s.base) (last s.base) := ⟨hf₀.1,hf₀.2.1,hf₀.2.2.trans hq.2.2⟩
  have hh : s.Runs J ((u.join p).join ((q i).restrict b (q i).last)) x := ⟨hf,ho⟩
  have hz' : z*S.B r ≤ s.best J - (x + pay ((u.join p).join ((q i).restrict b (q i).last))) := by
    rcases hz with hz|⟨hij,hb,hz⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg hz O.pos.2.2.1).trans
        (sub_nonneg.mpr (Board.runs_best O.orig.good hh))
    refine (mul_le_mul_of_nonneg_right hz O.pos.2.2.1).trans
      (O.wrong hh hij ?_).le
    intro d hd hd' _
    have hbd := (earlier (a := b) (b := d) (hb.trans_le hd')).le
    rw [join_right hm.1 hs.1.1 (hm.2.2.trans hs.1.2.1.symm) ee (hs.1.2.1.le.trans hbd)]
    exact site_piece hq.1.2.2.2.1 ⟨hbd,hd.2.2⟩
  rw [← excess O.orig.good hf J x v,stitch_cost hm hs.1,stitch_cost hu hp.1] at hz'
  unfold tail
  linarith

lemma incoming {a₀ : Layer}
    (hu : u.Across s.axis none (first s.base) a) (ho : s.offered J u.start x)
    (ha₀ : IsLayer none a₀) (hb : IsLayer none b)
    (h₀ : nearTime (8*r) a₀) (h₁ : nearTime (8*r) b) (ht : nearTime (8*r) a)
    (hgap : 1/16*r ≤ time b - time a₀) (hgap' : 1/16*r ≤ time b - time a)
    (hn : nearSite (K*S.W r) u.finish)
    (hc : |time a₀ - time a| ≤ δ*r)
    (hd : |((q i).site a₀ : ℝ) - u.finish| ≤ δ*S.W r)
    (z : ℝ) (hz : z ≤ 0 ∨ (i ≠ J ∧ time b < -(r/8) ∧ z ≤ ξ)) :
    classCost s v J + z*S.B r ≤ cost v u - x + tail v (q i) a₀ + η*S.B r := by
  have ho₀ := O.onBox i ha₀ h₀
  have ho₁ := O.onBox i hb h₁
  have he₁ := O.site i hb h₁
  have ha : IsLayer none a := hu.2.2 ▸ hu.1.2.1
  have hab : a₀ ≤ b := (earlier (by linarith [O.pos.1])).le
  have hδ := O.pos.2.2.2.1
  obtain ⟨p,hp,he⟩ := connect_near O.conn
    ⟨ha₀,hb,h₀,h₁,hgap,O.site i ha₀ h₀,he₁⟩ ⟨ha,hb,ht,h₁,hgap',hn,he₁⟩ hc
    (by simpa using mul_nonneg hδ O.pos.1.le) hd (by simpa using mul_nonneg hδ O.pos.2.1)
    (section_of (O.wit.runs i).1.1 ho₀ ho₁ hab)
  rw [tail_split (O.wit.runs i).1.1 ho₀ ho₁ hab]
  linarith [O.conclude hu ho ho₁ hp z hz]

end Outside

end TetrominoDeposition.Sh.SquareMatch.Join
