/-
Le Chen. I12c. Transfer ordinary contender slacks to the physical offers. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Layers

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Bar (edgeMarks mAVal mJVal historyReward)
open Witness (ticket ticket_iff high)

lemma issued (U : UprightPaths.{u}) (hn : good n) {l : Ordered.Offers}
    (hp : contender n (pre H) (pre 0) (ticket l) L p) :
    ∃ k, l.site k = p.start ∧
      (high n H l).unbotD 0 - (l.offer k + pay p) ≤ L := by
  obtain ⟨_,s,M,hs,hM,h⟩ := hp
  obtain ⟨k,hk,rfl⟩ := ticket_iff.mp hs
  rw [hM.unique (Witness.high_best U hn H l)] at h
  exact ⟨k,hk,h⟩

lemma tickets (U : UprightPaths.{u}) {w : Datum} (hn : good w.m)
    (hp : w.Through true L p) (hq : w.Through false L q) :
    let l := uprightOffers w.list
    ∃ k, l.site k = p.start ∧ q.start = l.j ∧
      mAVal w.m edgeMarks w.H l - (l.offer k + (historyReward p:ℝ)) ≤ 4*L ∧
      mJVal w.m edgeMarks w.H l - (historyReward q:ℝ) ≤ 4*L := by
  have h₁ := hp.1
  have h₂ := hq.1
  rw [Witness.ticket_eq] at h₁ h₂
  obtain ⟨k,hk,hp'⟩ := issued U hn (l := w.list) h₁
  obtain ⟨j,hj,hq'⟩ := issued U hn (l := Exchange.single w.list) h₂
  have conv (x : WithBot ℝ) : (quarter x).unbotD 0 = x.unbotD 0 / 4 := by
    cases x <;> simp [quarter]
  rw [← Witness.high_raw,conv] at hp'
  rw [Witness.high_single] at hq'
  let l := uprightOffers w.list
  change mAVal w.m edgeMarks w.H l / 4 -
    (w.list.offer k + (historyReward p:ℝ)/4) ≤ L at hp'
  change (quarter (Bar.mJBot w.m edgeMarks w.H l)).unbotD 0 -
    (0 + (historyReward q:ℝ)/4) ≤ L at hq'
  rw [conv] at hq'
  change mJVal w.m edgeMarks w.H l / 4 - (0 + (historyReward q:ℝ)/4) ≤ L at hq'
  refine ⟨k,hk,hj.symm,?_,?_⟩
  · change mAVal w.m edgeMarks w.H l - (4*w.list.offer k + (historyReward p:ℝ)) ≤ 4*L
    linarith only [hp']
  · change mJVal w.m edgeMarks w.H l - (historyReward q:ℝ) ≤ 4*L
    linarith only [hq']

lemma axis_path (hp : path n (pre H) (pre 0) p) :
    p.Across (Bar.edgeAxis n) none (before (-(H:ℝ))) (before 0) := by
  unfold path Anchor.path pre at hp
  rw [axis_eq,NNReal.coe_zero,neg_zero] at hp
  exact hp

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
