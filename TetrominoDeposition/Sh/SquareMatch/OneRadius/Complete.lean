/- Le Chen. Completing either exterior piece on the original axis. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Gaps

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
open Vacancy.SquareWindows (Step)
open Shells.Variables (before_after)
variable {Y : AxisZ} {t : Board} {z : Walk} {e : ℝ}

variable {N Q : Set (ℝ × Tag)} {K' A : ℝ}

namespace Walk

lemma Runs.restore (hz : Runs s Y J z) (hg : Off Y s.axis N)
    (hc : Clear (z.encounters N) (first s.base) (last s.base)) : Runs s s.axis J z := by
  refine ⟨Match.persist hz.left ?_,Match.persist hz.right ?_,hz.link,hz.start⟩
  · exact left_same hg (fun t i j => hc t i (j.trans (zero_last _))) le_rfl
  exact right_same hg (fun t i j => hc t (le_trans (by
    have : first s.base ≤ after 0 := hz.left.2.1.symm.le.trans
      (hz.left.1.2.2.1.trans hz.left.2.2.le)
    exact this) i) j) le_rfl

lemma full_low (o : Original S r D₀ ξ ξ' w τ R s) (hz : Runs s s.axis J z) (v : ℝ) :
    classCost s v J - τ*S.B r ≤ z.value v := by
  linarith [hz.excess o.good v,full_run o hz]

lemma front (hz : Runs s Y J z) (o : Original S r D₀ ξ ξ' w τ R s)
    (hg : Off Y s.axis N) (hc : Clear (z.encounters N) (first s.base) a)
    (hl : Local z r K a) (hτ : 0 ≤ τ*S.B r) (v : ℝ)
    (hu : u.Across s.axis none a (last s.base)) (he : u.start = z.position a) :
    classCost s v J - τ*S.B r ≤ z.partialCost v a + cost v u := by
  rcases lt_or_gt_of_ne hl.nz with hn|hn
  · have ha := hz.left_on o.room.1 hl.layer hl.near hn.le
    have hp := Match.portion (cutting Y) hz.left.1 (on_first hz.left.1) ha ha.2.1
      (left_same hg (fun t i j => hc t (hz.left.2.1.symm.le.trans i) j) hn.le)
    rw [position,ite_eq_left hn.le] at he
    have hm := stitch hp.1 hu (hp.2.2.trans he.symm)
    have hr : s.Runs J ((z.left.restrict z.left.first a).join u) z.offer := by
      refine ⟨⟨hm.1,hm.2.1.trans hz.left.2.1,hm.2.2⟩,?_⟩
      change s.offered J (z.left.site z.left.first) _
      rw [site_initial hz.left.1]
      exact hz.start
    have hb := Board.runs_best o.good hr
    rw [← sub_nonneg,← excess o.good hr.1 J z.offer v,stitch_cost hp.1 hu] at hb
    rw [partialCost,ite_eq_left hn.le,head]
    linarith
  have ha := hz.right_on o.room.2.1 hl.layer hl.near hn
  have ha' : after 0 ≤ a := flip hn
  have ht := hz.left.2.1.symm.le.trans (hz.left.1.2.2.1.trans hz.left.2.2.le)
  have hp := Match.persist (Y := s.axis) hz.left (left_same hg
    (fun t i j => hc t i (j.trans ha')) le_rfl)
  have hq := Match.portion (cutting Y) hz.right.1 (on_first hz.right.1) ha ha.2.1
    (right_same hg (fun t i j => hc t (ht.trans (hz.right.2.1.symm.le.trans i)) j)
      (by rw [hz.right.2.1]; exact le_rfl))
  rw [position,ite_eq_right hn.not_ge] at he
  have hm := stitch hq.1 hu (hq.2.2.trans he.symm)
  have hr : Runs s s.axis J
      ⟨z.left,(z.right.restrict z.right.first a).join u,z.bonus,z.offer⟩ := by
    refine ⟨hp,⟨hm.1,hm.2.1.trans hz.right.2.1,hm.2.2⟩,?_,hz.start⟩
    change Step z.left.finish (z.right.site z.right.first) _
    rw [site_initial hz.right.1]
    exact hz.link
  have hh := full_low o hr v
  simp only [value,stitch_cost hq.1 hu] at hh
  rw [partialCost,ite_eq_right hn.not_ge,head]
  linarith

lemma back (hz : Runs s Y J z) (o : Original S r D₀ ξ ξ' w τ R s)
    (hg : Off Y s.axis N) (hc : Clear (z.encounters N) a (last s.base))
    (hl : Local z r K a) (hτ : 0 ≤ τ*S.B r) (v : ℝ)
    (hu : u.Across s.axis none (first s.base) a) (he : u.finish = z.position a)
    (ho : s.offered i u.start x) :
    classCost s v i - τ*S.B r ≤ cost v u - x + z.value v - z.partialCost v a := by
  rcases lt_or_gt_of_ne hl.nz with hn|hn
  · have ha := hz.left_on o.room.1 hl.layer hl.near hn.le
    have h₀ := ha.2.2.trans hz.left.2.2.le
    have hp := Match.portion (cutting Y) hz.left.1 ha (on_last hz.left.1) ha.2.2
      (left_same hg (fun t i j => hc t i (j.trans (hz.left.2.2.le.trans (zero_last _))))
        (by rw [hz.left.2.2]; exact le_rfl))
    have hq := Match.persist (Y := s.axis) hz.right
      (right_same hg (fun t i j => hc t (h₀.trans i) j) le_rfl)
    rw [position,ite_eq_left hn.le] at he
    have e' := he.trans hp.2.1.symm
    have hm := stitch hu hp.1 e'
    have hr : Runs s s.axis i ⟨u.join (z.left.restrict a z.left.last),z.right,z.bonus,x⟩ := by
      refine ⟨⟨hm.1,hm.2.1,hm.2.2.trans hz.left.2.2⟩,hq,?_,ho⟩
      change Step (u.join _).finish z.right.start z.bonus
      rw [finish_stitch hu hp.1 e',hp.2.2]
      exact hz.link
    have hh := full_low o hr v
    simp only [value,stitch_cost hu hp.1] at hh
    rw [value,partialCost,ite_eq_left hn.le,full_cost hz.left.1 v a,tail]
    linarith
  have ha := hz.right_on o.room.2.1 hl.layer hl.near hn
  have hq := Match.portion (cutting Y) hz.right.1 ha (on_last hz.right.1) ha.2.2
    (right_same hg (fun t i j => hc t i (j.trans hz.right.2.2.le)) hn.le)
  rw [position,ite_eq_right hn.not_ge] at he
  have hm := stitch hu hq.1 (he.trans hq.2.1.symm)
  have hr : s.Runs i (u.join (z.right.restrict a z.right.last)) x :=
    ⟨⟨hm.1,hm.2.1,hm.2.2.trans hz.right.2.2⟩,ho⟩
  have hb := Board.runs_best o.good hr
  rw [← sub_nonneg,← excess o.good hr.1 i x v,stitch_cost hu hq.1] at hb
  rw [value,partialCost,ite_eq_right hn.not_ge,full_cost hz.right.1 v a,tail]
  linarith

end Walk

end TetrominoDeposition.Sh.SquareMatch.Join
