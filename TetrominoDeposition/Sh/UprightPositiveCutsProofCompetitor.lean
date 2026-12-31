/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Replace an option run by its ordinary prefix
followed by the best ordinary continuation from the input face. Only the two zero-time steps
and the change of continuation enter the loss. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofPieces

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {d : Data} {m : Counts} {o : Cut} {s : Exchange.System} {J : Bool}
  {opt : ZeroOption} {p : History} {c : ℝ} {K R : ℝ}

lemma change_cont (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hd : (d.atCut m o).Bounds K R) (hp : (system d m o).Runs opt J p c)
    (hx : |((p.site (before 0) + o.2 : ℤ) : ℝ)| ≤ K) :
    pay (p.restrict (Shells.after 0) p.last) ≤
      Windows.cont (system d m o) (p.site (before 0)) + R := by
  obtain ⟨hb,ha⟩ := cut_faces hs hp
  have hh := (instant_bound hp.1.1 hb ha rfl).1
  have hi : |p.site (Shells.after 0) - p.site (before 0)| ≤ 2 := by exact_mod_cast hh
  have hg := hd.2.2.2 (p.site (before 0)+o.2) (p.site (Shells.after 0)+o.2)
    (by exact hx.trans (by linarith)) (by rw [add_sub_add_right_eq_sub,abs_sub_comm]; exact hi.trans (by decide))
  apply (suffix_le paths hs hp).trans
  rw [cont_read,cont_read]
  linarith [(abs_le.mp hg).1]

lemma competitor (paths : UprightPaths.{u}) (hs : Windows.Admissible (system d m o))
    (hd : (d.atCut m o).Bounds K R) (hp : (system d m o).Runs opt J p c) :
    ∃ q a, path m (pre d.H) (pre 0) q ∧
      q.site (pre (d.atCut m o).r) = p.site (before 0) + o.2 ∧
      scored ((d.atCut m o).offers J) q a ∧ c + pay p ≤ a + R + 2 := by
  obtain ⟨f,hf,he,⟨k,hk,hc⟩,hfpay⟩ := prefix_read hs hp
  have hx : |(f.finish : ℝ)| ≤ K := by
    apply hd.2.2.1 f hf
    cases J
    · exact .inl hk.symm
    · exact .inr ⟨k,hk⟩
  obtain ⟨q,hq,hstart,hpay⟩ := exit_read paths hs (p.site (before 0))
  have ht := hf.2.2.trans hq.2.1.symm
  have hfg := (CuttingPlanarity.cutting (Anchor.axis m)).2.2 f q none hf.1 hq.1 ht
    (he.trans hstart.symm)
  refine ⟨f.join q,c+pay (f.join q),⟨hfg.1.1,hf.2.1,hq.2.2⟩,?_,?_,?_⟩
  · rw [← hf.2.2,CuttingPlanarity.join_left hf.1 hq.1 ht le_rfl]
    exact he
  · rw [offers,paid]
    exact ⟨k,hk.symm,by rw [hc]⟩
  · obtain ⟨hb,ha⟩ := cut_faces hs hp
    rw [he] at hx
    have h₁ := change_cont paths hs hd hp hx
    have h₂ := (instant_bound hp.1.1 hb ha rfl).2
    rw [Windows.pay_join,hfpay,hpay,Windows.three_pieces hp.1.1 hb ha Exchange.Windows.zero_after.le]
    linarith

end TetrominoDeposition.Sh.Upright.Refill.First
