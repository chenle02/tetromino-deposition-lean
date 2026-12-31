/-
Le Chen. At a radius where the path estimate of the shells holds, the option paths of
small slack stay in its range and visit both windows. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsNear

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Shells.Interior (shiftAxis)
open Shells.Variables (LongPaths Competes nearSite nearTime)
open Graphical (Counts good Time)

namespace System

variable {s : System} {L : ℝ} {o : ZeroOption} {J : Bool} {c : ℝ} {p q : History}

/-- A whole path of the family read around the cut. -/
lemma of_whole (hA : s.Admissible) (hq : Whole s.counts s.bits s.hor.toNNReal q) :
    ∃ p : History, p.Across s.axis none (before (-s.cut.1)) (before s.rest) ∧
      p.start + s.cut.2 = q.start ∧ p.reward = q.reward := by
  have h : SameLaunches (-s.rest) (before (-s.cut.1)) (before s.rest) s.axis
      (shiftAxis s.cut.2 (pastAxis s.counts s.bits)) := by
    intro t i e ha hc
    rw [Interior.shift_launch,← sub_eq_add_neg]
    exact (hA.reads t i e (time_le ha) (PassageAgreement.after_le_before.mp hc)).symm
  have h1 := (Interior.shift_across s.cut.2).mpr hq
  have e1 : before (-(s.hor.toNNReal:ℝ)) = moveLayer (-s.rest) (before (-s.cut.1)) := by
    rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
  have e2 : before (0:ℝ) = moveLayer (-s.rest) (before s.rest) := by
    rw [moveLayer_before]; simp
  rw [e1,e2] at h1
  obtain ⟨p,hp,he⟩ := of_moved h h1
  refine ⟨p,hp,?_,?_⟩
  · have := congrArg History.start he
    change q.start - s.cut.2 = p.start at this
    rw [← this]; ring
  · have := congrArg History.reward he
    rwa [Interior.shift_reward,movePath_reward,eq_comm] at this

/-- The list of the class J around the cut. -/
def offers (s : System) : Bool → Ordered.Offers
  | true => s.list
  | false => single s.list

lemma offers_best (s : System) (J : Bool) :
    mAVal s.counts s.bits s.hor.toNNReal (s.offers J) = s.best J := by
  cases J
  · exact single_mAVal
  · rfl

lemma runs_offer : s.Runs o J p c ↔
    p.Across s.axis o (before (-s.cut.1)) (before s.rest) ∧
      ∃ k, (s.offers J).site k = p.start + s.cut.2 ∧ c = (s.offers J).offer k := by
  refine and_congr_right fun _ => ?_
  cases J
  · constructor
    · rintro ⟨h,rfl⟩
      exact ⟨(0 : Fin 1),h.symm,rfl⟩
    · rintro ⟨k,h,rfl⟩
      exact ⟨h.symm,rfl⟩
  · rfl

/-- An option path of slack at most B competes with the ordinary paths. -/
lemma competes (hA : s.Admissible) (hr : s.Runs o J p c) {B : ℝ}
    (hs : s.best J - B ≤ c + p.reward)
    (hb : mABot s.counts s.bits s.hor.toNNReal (s.offers J) ≠ ⊥) :
    Competes s.axis o (Free (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer) B p := by
  obtain ⟨hp,k,hk,rfl⟩ := runs_offer.mp hr
  have hne : before (-s.cut.1) ≠ between ∧ before s.rest ≠ between :=
    ⟨((left_zero hA).trans_lt before_between).ne,
      (between_after.trans_le (zero_right hA)).ne'⟩
  have e1 : Variables.ordinary p.first = before (-s.cut.1) := by
    rw [hp.2.1,Variables.ordinary,ite_eq_right hne.1]
  have e2 : Variables.ordinary p.last = before s.rest := by
    rw [hp.2.2,Variables.ordinary,ite_eq_right hne.2]
  have hsc : ∀ (P : History → Prop) (u : History) (v : ℝ),
      Scores P (Free (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer) u v ↔
        P u ∧ ∃ k, (s.offers J).site k = u.start + s.cut.2 ∧
          v = (s.offers J).offer k + u.reward := by
    intro P u v
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨r,⟨u1,u2,⟨k,hk,rfl⟩,hu,rfl⟩,rfl⟩
      have : u2 = 0 := (WithBot.coe_injective hu).symm
      exact ⟨k,by rw [← hk]; ring,by rw [this,add_zero]⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨_,⟨(s.offers J).offer k,0,⟨k,by change (s.offers J).site k - s.cut.2 = _; rw [hk]; ring,rfl⟩,rfl,(add_zero _).symm⟩,rfl⟩
  refine ⟨s.best J,_,?_,(hsc _ _ _).mpr ⟨⟨hp.1,rfl,rfl⟩,k,hk,rfl⟩,hs⟩
  rw [e1,e2]
  refine .inr ⟨_,⟨?_,?_⟩,rfl⟩
  · obtain ⟨j,q,hq,hj,he⟩ := mABot_attained hA.good hb
    obtain ⟨u,hu,h1,h2⟩ := of_whole hA hq
    refine ⟨u,(hsc _ _ _).mpr ⟨hu,j,hj.trans h1.symm,?_⟩⟩
    rw [← offers_best,mAVal,he,h2]
    rfl
  · rintro v ⟨u,hu⟩
    obtain ⟨hv,j,hj,rfl⟩ := (hsc _ _ _).mp hu
    have h1 := toPast_across hA hv le_rfl le_rfl
    have e3 : moveLayer (-s.rest) (before (-s.cut.1)) = before (-(s.hor.toNNReal:ℝ)) := by
      rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
    have e4 : moveLayer (-s.rest) (before s.rest) = before (0:ℝ) := by
      rw [moveLayer_before]; simp
    rw [e3,e4] at h1
    have h2 := le_best (l := s.offers J) (k := j) hA.good h1 (by rw [toPast_start]; exact hj)
    rwa [toPast_reward,offers_best] at h2

/-- Part 2 at one radius r with units W and B. -/
theorem stays_at (hA : s.Admissible) {e w v r W B T K Λ δ w₀ M : ℝ}
    (hN : s.NearCut L e w) (hr : 0 < r) (hT : 8 ≤ T)
    (hLB : 5*L ≤ B) (hw : w ≤ K*W) (hw' : w ≤ w₀/2*W)
    (hb : ∀ J, mABot s.counts s.bits s.hor.toNNReal (s.offers J) ≠ ⊥)
    (h1 : r ≤ s.hor) (h2 : s.hor ≤ M)
    (hsite : ∀ J k, |((s.offers J).site k:ℝ) - s.cut.2| ≤ M)
    (hP : ∀ o ∈ sixOptions, LongPaths s.axis o v r W B T K Λ δ (w₀/2) M)
    {h : ℝ} (hhδ : h ≤ δ) (hhT : h ≤ T) : s.Stays L (8*r) (Λ*W) (h*r) (w₀*W) := by
  intro o ho J p c hr' hs a ha
  have hp := hr'.1
  have hdur : p.duration = s.hor := by
    rw [History.duration,hp.2.1,hp.2.2]
    change s.rest - -s.cut.1 = _
    rw [rest]; ring
  have hz : p.On o (before 0) := ⟨.inl rfl,by rw [hp.2.1]; exact left_zero hA,by
    rw [hp.2.2]; exact (before_between.trans between_after).le.trans (zero_right hA)⟩
  have hsz := (hN o ho J p c hr').2 hs (before 0) hz rfl
  have hC := hP o ho (s.offers J).size (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer
    (fun k => by
      change |(((s.offers J).site k - s.cut.2 : ℤ):ℝ)| ≤ M
      push_cast
      exact hsite J k) p (by rw [hdur]; exact h1) (by rw [hdur]; exact h2)
    (by rw [hp.2.1]; change -s.cut.1 ≤ 0; linarith [hA.time.1])
    (by rw [hp.2.2]; exact (rest_pos hA).le)
    (competes hA hr' (by linarith) (hb J))
    ⟨before 0,hz,by
      change |(0:ℝ)| ≤ T*r
      rw [abs_zero]; positivity,hsz.trans hw⟩
  have h8 : 8*r ≤ T*r := by gcongr
  refine ⟨fun h3 => hC.1 a ha (h3.trans h8),fun h3 => ?_⟩
  have hhr : h*r ≤ T*r := by gcongr
  have hnt : nearTime (T*r) a := h3.le.trans hhr
  have hn0 : nearTime (T*r) (before 0) := by
    change |(0:ℝ)| ≤ T*r
    rw [abs_zero]; positivity
  have hhr' : h*r ≤ δ*r := by gcongr
  have h4 : |(p.site a:ℝ) - p.site (before 0)| ≤ w₀/2*W := by
    rcases le_total a (before 0) with h5 | h5
    · have h6 := (hC.2 a (before 0) ha hz h5 hnt hn0).2 (by
        change 0 - time a ≤ _
        have := neg_abs_le (time a)
        linarith)
      rwa [abs_sub_comm]
    · exact (hC.2 (before 0) a hz ha h5 hn0 hnt).2 (by
        change time a - 0 ≤ _
        have := le_abs_self (time a)
        linarith)
  have h5 := abs_sub_abs_le_abs_sub (p.site a:ℝ) (p.site (before 0))
  have : w₀/2*W + w₀/2*W = w₀*W := by ring
  linarith

end System

end TetrominoDeposition.Exchange
