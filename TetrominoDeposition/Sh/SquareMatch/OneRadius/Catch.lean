/- Le Chen. Both faces of an original window and all its intermediate positions. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Prefix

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

lemma margin (hr : 0 < r) (hh : h ∈ Ioo 0 (1/16))
    (ha : 8*r ≤ s.o.1) (hb : 8*r ≤ s.rest) :
    first s ≤ before (-(h*r)) ∧ after (h*r) ≤ last s := by
  have hu : h*r < 8*r := mul_lt_mul_of_pos_right (by linarith [hh.2]) hr
  exact ⟨(earlier (a := first s) (b := before (-(h*r))) (neg_lt_neg (hu.trans_le ha))).le,
    (earlier (a := after (h*r)) (b := last s) (hu.trans_le hb)).le⟩

lemma fits (hr : 0 < r) (hh : h ∈ Ioo 0 (1/16))
    (ha : 8*r ≤ s.o.1) (hb : 8*r ≤ s.rest) (hv : s.Valid) :
    (windows S r D h w).Fits s := by
  have hm := margin hr hh ha hb
  have hp := mul_pos hh.1 hr
  exact ⟨before_layer _ _,after_layer _ _,neg_neg_of_pos hp,hp,
    (place_first hv).symm.le.trans ((Vacancy.SquareWindows.place_le s).mpr hm.1),
    ((Vacancy.SquareWindows.place_le s).mpr hm.2).trans (place_last s).le⟩

lemma inside (hw : w < 1/4) (hD : 1 ≤ D) (hW : 0 < W) {i : ℤ} (hi : nearSite (w*W) i) :
    |(i : ℝ)| < D/2*W :=
  lt_of_le_of_lt hi (mul_lt_mul_of_pos_right (by linarith) hW)

namespace AtScale

variable (z : AtScale S v r R w h τ K δ η X)
include z

lemma motion (hp : Controlled p v (8*r) (K*S.W r) (K*S.B r) (δ*r) (η*S.W r))
    (ho : p.On none (after 0)) (hz : nearSite (τ*S.W r) (p.site (after 0)))
    (ha : p.On none a) (ht : |time a| ≤ h*r) : nearSite (w*S.W r) (p.site a) := by
  have hn : nearTime (8*r) a :=
    ht.trans (mul_le_mul_of_nonneg_right (by linarith [z.short.2]) z.pos.le)
  have he := ht.trans (mul_le_mul_of_nonneg_right z.delta z.pos.le)
  have h₀ : time (after 0) = 0 := rfl
  have hdiff : |(p.site a : ℝ) - p.site (after 0)| ≤ η*S.W r := by
    rcases le_total a (after 0) with h1|h2
    · rw [abs_sub_comm]
      exact (hp.2 _ _ ha ho h1 hn (at_zero z.pos)).2 (by linarith [(abs_le.mp he).1])
    exact (hp.2 _ _ ho ha h2 (at_zero z.pos) hn).2 (by linarith [(abs_le.mp he).2])
  have he' := mul_le_mul_of_nonneg_right (show η+τ ≤ w by
    linarith [z.slack,z.error,z.window.1]) z.width.le
  unfold nearSite at *
  linarith [abs_sub_abs_le_abs_sub ((p.site a : ℝ)) (p.site (after 0))]

lemma catch_all (H : Around s X) (hs : Ready S r L τ R s)
    (hD : 1 ≤ D) (hL : 5*L ≤ τ*S.B r) : (windows S r D h w).Catches s L := by
  intro opt ho J p m q x u hx
  obtain ⟨f,hf,he,hfc⟩ := z.extend H u ho hx hs hL
  have hqc := z.suffix H u ho hx hs hL
  have hq := suffix_path H u
  have hp := prefix_path H u
  obtain ⟨ha,hb⟩ := margin z.pos z.short hs.room.1 hs.room.2.1
  have hr := mul_pos z.short.1 z.pos
  have h₁ : before (-(h*r)) ≤ after 0 :=
    (earlier (a := before (-(h*r))) (b := after 0) (neg_neg_of_pos hr)).le
  have h₂ : after 0 ≤ after (h*r) :=
    (earlier (a := after 0) (b := after (h*r)) hr).le
  have h₀ := (hs.options _ ho _ _ _ _ _ u).2 hx
  have hl (a) (ha' : IsLayer none a) (hl : before (-(h*r)) ≤ a) (hu : a ≤ after 0) :
      nearSite (w*S.W r) (p.site (s.place a) - s.o.2) := by
    rw [← local_site,← he a hu]
    refine z.motion hfc ⟨after_layer _ _,hf.2.1.le.trans (ha.trans h₁),
      (zero_last s).trans hf.2.2.symm.le⟩ ?_ ⟨ha',hf.2.1.le.trans (ha.trans hl),
        hu.trans ((zero_last s).trans hf.2.2.symm.le)⟩ ?_
    · rw [he _ le_rfl,← hp.2.2]
      change nearSite _ (localPath s p).finish
      rw [local_finish]
      exact near_start _ h₀.1
    · exact abs_le.mpr ⟨time_mono hl,(time_mono hu).trans hr.le⟩
  have hu (a) (ha' : IsLayer none a) (hl : after 0 ≤ a) (hu : a ≤ after (h*r)) :
      nearSite (w*S.W r) (q.site (s.place a) - s.o.2) := by
    rw [← local_site]
    refine z.motion hqc ⟨after_layer _ _,hq.2.1.le,(zero_last s).trans hq.2.2.symm.le⟩
      ?_ ⟨ha',hq.2.1.le.trans hl,(hu.trans hb).trans hq.2.2.symm.le⟩ ?_
    · rw [← hq.2.1,site_initial hq.1]
      exact near_start _ h₀.2.2
    · exact abs_le.mpr ⟨(neg_nonpos.mpr hr.le).trans (time_mono hl),time_mono hu⟩
  refine ⟨hl _ (before_layer _ _) le_rfl h₁,hu _ (after_layer _ _) h₂ le_rfl,
    fun a h i j => inside z.window.2 hD z.width (hl a h i j),?_,
    fun a h i j => inside z.window.2 hD z.width (hu a h i j)⟩
  exact inside z.window.2 hD z.width (near_start _ (h₀.2.1.trans
    (mul_le_mul_of_nonneg_right (by linarith [z.slack,z.window.1]) z.width.le)))

end AtScale

end TetrominoDeposition.Sh.SquareMatch.Join
