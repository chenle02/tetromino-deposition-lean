/-
Le Chen. Square IV.2. Every admitted trial factors through one history of the zero-option
shell system. The competing paths in the price comparison have the same offered start and a
free end. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Observe

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Graphical Shells Anchor Exchange Cuts Refill
open Shells.Variables (nearTime nearSite time_mono earlier before_after before_layer after_layer)
open Cell (AxisZ)

variable {d : Data} {z : Cut} {X : AxisZ} {n : Counts} {a b c : Layer}
  {p q u : History} {v r K Z δ η B W H R L : ℝ} {o : ZeroOption}

lemma transfer_split (hn : good n) (hX : RegularAxis X) (h : View (origin d z) z.2 X n)
    (hr : 0 < r) (hw : 0 ≤ W) (hk : 1 ≤ K) (hη : 0 < η) (hL : 1 ≤ L)
    (ready : CommonShell.Ready d z r H)
    (run : ∀ o, Variables.Square.LongPaths X o v r W B 56 K L δ η (d.n^H))
    (hl : 58*r ≤ z.1) (hu : z.1+58*r ≤ d.T) :
    Split (trial d n z) W B r (L+1) δ η := by
  let t := trial d n z
  let s := origin d z
  intro opt _ J p m q a hrun hv hx
  obtain ⟨hp,hq,u,j,b,_,⟨i,hi,hu'⟩,hm,hq',ha⟩ := hrun
  have hz := ready.1
  have face : Vacancy.face d.T z.1.toNNReal = after s := face_time hz (by linarith only [hl,hr])
  have hp' : path n (pre d.T) (after s) p := face ▸
    (show path n (pre d.T) (Vacancy.face d.T z.1.toNNReal) p from hp)
  have hq'' : path n (after s) (post 0) q := face ▸
    (show path n (Vacancy.face d.T z.1.toNNReal) (post 0) q from hq)
  have h0 : time (after s) ≤ 0 := sub_nonpos.mpr hz.2
  have left := h.outward h0 hp'
  have right := h.outward last_time.le hq''
  have he : moveLayer (-origin d z) (after s) = after 0 := by
    rw [moveLayer_after]; unfold s; rw [add_neg_cancel]
  rw [he] at left right
  have hmid : if j = some (carry (-s) (-z.2) p).finish then
      |(m-z.2) - (carry (-s) (-z.2) p).finish| ≤ 1
      else m-z.2 = (carry (-s) (-z.2) p).finish := by
    rw [carry_finish,← sub_eq_add_neg,sub_sub_sub_cancel_right,sub_left_inj]
    exact hm
  have hshift : (carry (-s) (-z.2) q).start =
      if b then (m-z.2)-1 else m-z.2 := by
    rw [carry_start,hq']
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have hbefore := in_center hr hl hu (show |time (before 0)| ≤ 8*r by
    rw [Variables.time_before,abs_zero]; positivity)
  obtain ⟨w,hw',hs,hwv,ep,eq,lft,rgt⟩ :=
    Variables.Square.connect (cuttingPlanarity X hX).1 left right hbefore.1 j b (m-z.2) hmid hshift
  have hscore : t.best J - B ≤ (t.cls J).offer i + w.anchorReward := by
    rw [hwv,History.anchorReward_eq left.1,History.anchorReward_eq right.1,
      carry_finish,← sub_eq_add_neg]
    change t.best J - B ≤ (t.cls J).offer i + (pay (carry (-s) (-z.2) p) +
      (if j = some (p.finish-z.2) then 1 else 0) + pay (carry (-s) (-z.2) q))
    rw [carry_pay,carry_pay,← add_assoc,← add_assoc,← hu']
    exact hv.trans_eq ha
  have hwx : w.start + z.2 = (t.cls J).site i := by
    rw [hs,carry_start,neg_add_cancel_right]; exact hi
  have hstart : nearSite (d.n^H) w.start := by
    have hc : t.cls J ∈ ({d.A,d.right} : Set Sources) := by
      cases J <;> simp [t,trial,Vacancy.Trial.cls]
    rw [eq_sub_of_add_eq hwx]
    exact sub_site (ready.2.2.2 _ hc i)
  have hvisit : Variables.Visit w (some (j,b)) (56*r) (K*W) := by
    refine ⟨_,on_across hw' (before_layer _ _) hbefore.1 hbefore.2,?_,?_⟩
    · rw [nearTime,Variables.time_before,abs_zero]; positivity
    · rw [nearSite,ep,carry_finish,Int.cast_add,Int.cast_neg,← sub_eq_add_neg]
      exact hx.1.trans (le_mul_of_one_le_left hw hk)
  have ctl := apply_long ready (run _) hw' (offered hn h i hw' hwx hscore v) hstart hvisit
  intro c hc ht
  exact observe hr hη hw hL hl hu hz left hw' ctl hx.1 hx.2.2 ep eq lft rgt hc ht

end TetrominoDeposition.Sh.AnchorShell
