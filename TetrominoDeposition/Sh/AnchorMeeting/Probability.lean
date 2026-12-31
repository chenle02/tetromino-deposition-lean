/-
Le Chen. T:sh-order. Averaging over paths and proposals. Book, Chapters 13 and 20. Adapted from
Cell.WinningConditional, WinningMean and WinningOrdinary.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Winning

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

/-- Fix the ordinary clock before averaging over proposed rings
and their success bits. -/
lemma win_given_path (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (ho : good O.1.1)
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ)
    (hd : (anchorDescendants u r T O.1.1).Finite ∧ OrdConnected (anchorDescendants u r T O.1.1)) :
    3/4 * fitTotal u r T m Λ O ≤ markedCost u r T Λ (noRecent r T) O +
      ∫ z, winningTotal u r T b m Λ (repeatAgainst (parentRecord N B R) O z)
        ∂P.prod (coinLaw δ) := by
  have hw (z : Ω × Bits) : winningTotal u r T b m Λ (repeatAgainst (parentRecord N B R) O z) =
      ∑ i ∈ Λ, winTerm (parentRecord N B R) O u r T b m Λ i z :=
    winningTotal_eq (p:=repeatAgainst (parentRecord N B R) O z)
      (fitTotal_bounds ho hd.1 hd.2 m Λ).2 b
  simp_rw [hw]
  rw [integral_finsetSum _ (fun i _ => winTerm_int (parentRecord_meas h hr) O δ _ _ _ _ _ _ i),
    markedCost,← Finset.sum_add_distrib,fitTotal,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => winTerm_lower h hr hrt hb hs ho u m Λ i

lemma win_average (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    let H := parentRecord N B R
    3/4 * (∫ ω, fitTotal u r T m Λ (H ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) +
      ∫ z, winningTotal u r T b m Λ (repeatCopies H z) ∂P.prod (P.prod (coinLaw δ)) := by
  intro H
  let W := fun z => winningTotal u r T b m Λ (repeatCopies H z)
  let L := P.prod (coinLaw δ)
  let G := markedCost u r T Λ (noRecent r T)
  have mh : Measurable H := parentRecord_meas h hr
  have hi : Integrable W (P.prod L) :=
    winningTotal_int (repeatCopies_meas mh) _ _ _ _ _ _
  have hg : Integrable (G ∘ H) P :=
    bounded_test mh.aemeasurable (markedCost_meas u r T Λ (noRecent_meas r T))
      (markedCost_bounds _ _ _ _ _)
  have hp : Integrable (fun ω => 3/4 * fitTotal u r T m Λ (H ω)) P :=
    (fitTotal_int h hr u r T m Λ).const_mul _
  rw [← integral_const_mul,integral_prod _ hi]
  refine le_trans ?_ (add_le_add_left (noRecent_cost h hr u hrt Λ) _)
  change _ ≤ (∫ ω, (G ∘ H) ω ∂P) + (∫ ω, ∫ z, W (ω,z) ∂L ∂P)
  rw [← integral_add hg hi.integral_prod_left]
  apply integral_mono_ae hp (hg.add hi.integral_prod_left)
  filter_upwards [(depth_and_good h.1).2,finite_interval h.1 u hrt]
    with ω hw hd
  exact win_given_path (O:=H ω) h hr hrt hb hs hw u m Λ hd

lemma win_ordinary (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    let H := parentRecord N B R
    3/4 * (∫ ω, fitTotal u r T m Λ (H ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) +
      ∫ z, winningTotal u r T b m Λ (repeatCandidate H z) ∂P.prod (fieldLaw δ) := by
  intro H
  have hh := (repeat_distribution h hr δ).comp (winningTotal_meas u r T b m Λ)
  exact (win_average h hr hrt hb hs u m Λ).trans_eq
    (congrArg (fun x => Real.exp (-((T:ℝ)-(r:ℝ))/2) + x) hh.integral_eq.symm)

lemma win_integrable (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    Integrable (fun z => winningTotal u r T b m Λ
      (repeatCandidate (parentRecord N B R) z)) (P.prod (fieldLaw δ)) :=
  winningTotal_int (proposalLaw α β δ Ω P N B R h hr).measurable _ _ _ _ _ _

end TetrominoDeposition.Sh.Meeting.Box
