/- Le Chen. Removing the cut option at a cost of at most one reward and a quarter scale. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Motion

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

open Vacancy (Trial)
open Shells.Variables (time_mono nearTime nearSite Visit)
open scoped NNReal

variable {s : Trial} {X : AxisZ} {a b c : Layer} {p q : History}
  {S : Scales} {v r L τ R w h D : ℝ}

open Shells.CuttingPlanarity
variable {opt : ZeroOption} {J : Bool} {m : ℤ} {x : ℝ}

variable {i j k l : ℤ} {K A δ η W B : ℝ}

open Shells.Variables (earlier before_layer after_layer)
variable {E : Match.Bounds} {Φ : Finset (ℝ × ℝ × ℝ)}

namespace AtScale

variable (z : AtScale S v r R w h τ K δ η X)
include z

lemma reconnect (H : Around s X) (u : s.Runs opt J p m q x)
    (ho : opt ∈ sixOptions) (hx : s.best J - 5*L ≤ x) (hs : Ready S r L τ R s)
    (hL : 5*L ≤ τ*S.B r) :
    ∃ f, f.Across X none (after 0) (last s) ∧ f.start = (localPath s p).finish ∧
      pay (localPath s q) ≤ pay f + (1/4)*S.B r := by
  have hq := suffix_path H u
  have hw := (hs.options _ ho _ _ _ _ _ u).2 hx
  have hi : nearSite (τ*S.W r) (localPath s p).finish := by
    rw [local_finish]
    exact near_start _ hw.1
  have hj : nearSite (τ*S.W r) (localPath s q).start := near_start _ hw.2.2
  have hs' := z.slack_W.trans (mul_le_mul_of_nonneg_right z.one z.width.le)
  have hr := z.pos
  have hl : after 0 ≤ after (r/2) :=
    (earlier (show time (after 0) < time (after (r/2)) from half_pos hr)).le
  have hu : after (r/2) ≤ last s :=
    (earlier (a := after (r/2)) (b := last s) (show r/2 < (s.rest : ℝ) by linarith [hs.room.2.1])).le
  have hm : (localPath s q).On none (after (r/2)) :=
    ⟨after_layer _ _,hq.2.1.le.trans hl,hu.trans hq.2.2.symm.le⟩
  have ht : nearTime (8*r) (after (r/2)) := by
    change |r/2| ≤ _
    rw [abs_of_pos (half_pos hr)]
    linarith
  have hk := (z.suffix H u ho hx hs hL).1 _ hm ht
  obtain ⟨A,d,hd,he,hc⟩ := z.connect
  have hδ := mul_le_mul_of_nonneg_right he z.width.le
  have hdiff : |((localPath s q).start : ℝ) - (localPath s p).finish| ≤ d*S.W r :=
    (abs_sub _ _).trans (by unfold nearSite at hi hj; linarith)
  obtain ⟨f,hf,h₁,_,h₂⟩ := move_start hc (mul_pos hd hr).le (mul_pos hd z.width).le hq hm
    ⟨after_layer _ _,after_layer _ _,at_zero hr,ht,show 1/16*r ≤ r/2-0 by linarith,
      le_trans hj hs',hk⟩ (le_trans hi hs') hdiff
  exact ⟨f,hf,h₁,h₂⟩

lemma full (H : Around s X) (hs : Ready S r L τ R s) (hp : p.Across X none (first s) (last s))
    (J : Bool) (i : Fin (s.cls J).size) (hi : p.start = (s.cls J).site i - s.o.2)
    (hx : s.best J ≤ (s.cls J).offer i + pay p + S.B r)
    (hn : nearSite (1*S.W r) (p.site (after 0))) :
    Controlled p v (8*r) (K*S.W r) (K*S.B r) (δ*r) (η*S.W r) := by
  have hfree : NearFree X v (S.B r) p := by
    refine ⟨hp.1,fun q hq eq => ?_⟩
    rw [hp.2.1,hp.2.2] at hq
    have hy := best_ge H hq J i (eq.trans hi)
    unfold Refill.cost
    rw [same_duration hp hq]
    linarith
  have hd : p.duration = s.T := by
    rw [History.duration,hp.2.1,hp.2.2]
    change (s.rest : ℝ) - -s.o.1 = _
    rw [rest_age hs.valid]
    ring
  have ha : first s < after 0 :=
    earlier (show -s.o.1 < 0 by linarith [hs.valid.2.2.1])
  have ht : r ≤ p.duration := by linarith [hs.room.1,z.pos,hs.valid.2.2.2]
  apply z.long p ht (hd.le.trans hs.room.2.2) _ _ hfree
  · rw [hi]
    exact near_start _ (hs.sites J i)
  · exact ⟨_,⟨after_layer _ _,hp.2.1.le.trans ha.le,
      (zero_last s).trans hp.2.2.symm.le⟩,at_zero z.pos,hn⟩
  · rw [hp.2.1]
    exact neg_nonpos.mpr hs.valid.2.2.1.le
  · rw [hp.2.2]
    exact s.rest.coe_nonneg

lemma extend (H : Around s X) (u : s.Runs opt J p m q x)
    (ho : opt ∈ sixOptions) (hx : s.best J - 5*L ≤ x) (hs : Ready S r L τ R s)
    (hL : 5*L ≤ τ*S.B r) :
    ∃ f, f.Across X none (first s) (last s) ∧
      (∀ a, a ≤ after 0 → f.site a = (localPath s p).site a) ∧
      Controlled f v (8*r) (K*S.W r) (K*S.B r) (δ*r) (η*S.W r) := by
  have hp := prefix_path H u
  obtain ⟨g,hg,eg,cg⟩ := z.reconnect H u ho hx hs hL
  obtain ⟨i,hi,hx'⟩ := offer_index u
  have hj := stitch hp hg eg.symm
  have he (a) (ha : a ≤ after 0) : ((localPath s p).join g).site a =
      (localPath s p).site a :=
    join_left hp.1 hg.1 (hp.2.2.trans hg.2.1.symm) (ha.trans hp.2.2.symm.le)
  refine ⟨_,hj,he,z.full H hs hj J i hi ?_ ?_⟩
  · rw [pay_join]
    linarith [z.big,z.slack_B]
  · rw [he _ le_rfl,← hp.2.2]
    change nearSite _ (localPath s p).finish
    rw [local_finish]
    exact near_start _ (((hs.options _ ho _ _ _ _ _ u).2 hx).1.trans z.slack_W)

end AtScale

end TetrominoDeposition.Sh.SquareMatch.Join
