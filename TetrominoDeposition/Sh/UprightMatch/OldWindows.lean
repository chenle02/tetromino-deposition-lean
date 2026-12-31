/-
Le Chen. T:sh-order, I14c. The windows of an original work under the
tests 1 and 2 alone: a near optimal path is near the cut by test 2, and it
moves little up to the two faces by test 1.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Assemble

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Graphical (Counts)
open Exchange Exchange.Match
open Cell (AxisZ)
open Shells Shells.Variables

universe u

lemma fits {s : System} {S : Scales} {r D h w : ℝ} (h0 : 0 < h*r)
    (h1 : h*r ≤ s.cut.1) (h2 : h*r < s.rest) : Windows.Fits (Matching.pair S r D h w) s :=
  ⟨before_layer _ _,after_layer _ _,Interior.cyl_before (by linarith),
    show -(h*r) < 0 by linarith,show 0 < h*r from h0,
    PassageAgreement.after_le_before.mpr h2⟩

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R L : ℝ}

theorem oldWindows (paths : UprightPaths.{u}) (hz : Sizes g S r) (hD : c.D₁ ≤ D)
    (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) (h0 : 0 < h) (hh : h ≤ g.h₀) {X : AxisZ} {d : Cuts.Data}
    {m : Counts} {o : Cut} (hT : Matching.Passes E (g.tests D) S v r h R X)
    (hX : Matching.Sees X (Refill.system d m o)) (hO : Matching.Ready S r L a.τ R d m o) :
    Windows.Fits (Matching.pair S r D h f.w) (Refill.system d m o) ∧
      Windows.Catches (Matching.pair S r D h f.w) (Refill.system d m o) L := by
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have hhr : 0 < h*r := mul_pos h0 hr
  have h16 : h*r ≤ 1/16*r := mul_le_mul_of_nonneg_right (hh.trans g.sixteenth.le) hr.le
  obtain ⟨r1,r2,r3⟩ := hO.room
  have rest : (Refill.system d m o).rest = (d.H:ℝ)-o.1 := rfl
  refine ⟨fits hhr (show h*r ≤ o.1 by linarith) (by rw [rest]; linarith),?_⟩
  have hX' : Alike (Refill.system d m o) X (Refill.system d m o).axis := hX
  rw [← onAxis_catches hX']
  have hA := able paths (onAxis_admissible hX' hO.admissible)
  intro opt ho J p e hp hs
  have hp' := (onAxis_runs hX').mp hp
  have near := (hO.options opt ho J p e hp').2 hs
  have hτ : a.τ ≤ 1 := ((a.lines h1 h' D).2.2.2.2.1).trans h1
  have hτB : a.τ*S.B r ≤ S.B r := mul_le_of_le_one_left hz.B_pos.le hτ
  have hL := hO.slack
  obtain ⟨q,b,hq,-⟩ := (hA.top J).1
  -- the layers between the two faces are on the path, within r of the cut
  have on {x : Layer} (hx : IsLayer opt x) (x1 : before (-(h*r)) ≤ x) (x2 : x ≤ after (h*r)) :
      p.On opt x := by
    refine ⟨hx,?_,?_⟩
    · rw [hp.1.2.1]
      exact (Interior.cyl_before (show -o.1 ≤ -(h*r) by linarith)).trans x1
    · rw [hp.1.2.2]
      exact x2.trans (PassageAgreement.after_le_before.mpr
        (show h*r < (d.H:ℝ)-o.1 by linarith))
  have tm {x : Layer} (x1 : before (-(h*r)) ≤ x) (x2 : x ≤ after (h*r)) : |time x| ≤ h*r :=
    abs_le.mpr ⟨Prod.Lex.monotone_fst _ _ x1,Prod.Lex.monotone_fst _ _ x2⟩
  have nt {x : Layer} (h : |time x| ≤ h*r) : nearTime (8*r) x :=
    show |time x| ≤ 8*r by linarith
  have c1 : before (-(h*r)) ≤ before 0 := Interior.cyl_before (by linarith)
  have c2 : before 0 ≤ after (h*r) :=
    (Interior.cyl_before hhr.le).trans (before_after _).le
  have o0 := on (before_layer opt 0) c1 c2
  have n0 : |(p.site (before 0):ℝ)| ≤ a.τ*S.W r := near _ o0 rfl
  have P := (all_pass hT.2.2 hr.le hW.le opt).middle
  have K1 := c.K_one
  have hc := long_control hA hp (by linarith [hL.2]) hq (show r ≤ (d.H:ℝ) by linarith) r3
    hO.sites P.long ⟨before 0,o0,nt (tm c1 c2),
      n0.trans (mul_le_mul_of_nonneg_right (hτ.trans K1) hW.le)⟩
  have small : g.η+a.τ ≤ f.w := by
    have := g.window; have := g.seven; have := a.slack; have := g.posε; have := g.pos
    linarith
  have hd : h ≤ E.d c.K 1 g.η := by linarith [g.h_η]
  have hdr := mul_le_mul_of_nonneg_right hd hr.le
  have fin {i : ℤ} (hi : |(i:ℝ)-p.site (before 0)| ≤ g.η*S.W r) : |(i:ℝ)| ≤ f.w*S.W r := by
    have k1 := abs_sub_abs_le_abs_sub (i:ℝ) (p.site (before 0))
    have k2 := mul_le_mul_of_nonneg_right small hW.le
    linarith
  have a0 := on (before_layer opt (-(h*r))) le_rfl (c1.trans c2)
  have a1 := on (after_layer opt (h*r)) (c1.trans c2) le_rfl
  refine ⟨fin ?_,fin ?_,fun x hx x1 x2 => ?_⟩
  · rw [abs_sub_comm]
    exact (hc.2 _ _ a0 o0 c1 (nt (tm le_rfl (c1.trans c2))) (nt (tm c1 c2))).2
      (show 0 - -(h*r) ≤ _ by linarith)
  · exact (hc.2 _ _ o0 a1 c2 (nt (tm c1 c2)) (nt (tm (c1.trans c2) le_rfl))).2
      (show h*r-0 ≤ _ by linarith)
  · refine (hc.1 x (on hx x1 x2) (nt (tm x1 x2))).trans_lt ?_
    obtain ⟨-,-,-,-,b5,-⟩ := c.box
    exact mul_lt_mul_of_pos_right (by linarith) hW

end TetrominoDeposition.Sh.Upright.MatchPort
