/-
Le Chen. Chapter 20. Shift the successful pair values using Q0. Adapted from
Cell.PowerConnectionProbe and Cell.PowerConnectionRoute, with payment for every move.
-/
module

public import TetrominoDeposition.Sh.Tests.ConnectionPaths
public import TetrominoDeposition.Sh.Tests.LocalTail
public import TetrominoDeposition.Cell.PowerConnectionBudget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Shells Anchor CuttingPlanarity
open scoped Classical

namespace Connection

open Cell.PowerConnection

variable {n : Counts} {t d b : Time} {y : ℤ} {v δ : ℝ}

/-- The maximum with zero also excludes the sentinel for a missing pair. -/
def offered (v δ : ℝ) (t : Time) (y : ℤ) : Set AnchorField :=
  {X | ∃ z : ℤ, |(z : ℝ) - y| ≤ δ * t ∧
    max 0 (v * t - δ * t) ≤ (X y (initialWindow t)).1 (z-y)}

lemma offered_meas (v δ : ℝ) (t : Time) (y : ℤ) : MeasurableSet (offered v δ t y) := by
  apply test_exists
  intro z
  have m : MeasurableSet {X : AnchorField | max 0 (v * t - δ * t) ≤
      (X y (initialWindow t)).1 (z-y)} := measurableSet_le measurable_const (by fun_prop)
  exact (MeasurableSet.const (|(z : ℝ) - y| ≤ δ * t)).inter m

lemma has_offer (hn : good n) (h : ¬segmentFailure n v t t y δ) :
    anchorField 1 n ∈ offered v δ t y := by
  obtain ⟨p,hp,hs,hw⟩ := (flat_max pathAgreement pathMaxima scoreMaxima hn (s := 0) bot_le y).1
  have no : ¬ (δ * (t : ℝ) < |(p.finish : ℝ) - y| ∨
      δ * (t : ℝ) < |pay (p.restrict (pre t) (pre 0)) - v * t|) := by
    intro bad
    refine h ⟨p,hp,hs,hw.symm,?_⟩
    rw [tsub_self]
    simpa only [History.finish,hp.2.2] using bad
  refine ⟨p.finish,le_of_not_gt (fun e => no (.inl e)),?_⟩
  have lo := (abs_le.mp (le_of_not_gt (fun e => no (.inr e)))).1
  have len : pay (p.restrict (pre t) (pre 0)) ≤ pay p :=
    Nat.cast_le.mpr (List.length_filter_le _ _)
  have hv : pay p ∈ valuesAt 1 n full 0 t p.finish y :=
    ⟨p.word,(moves_iff hn bot_le).mpr ⟨p,hp,hs,rfl,rfl,rfl⟩⟩
  have he := le_best (s := 0) hn bot_le hv
  refine (max_le (pay_nn p) (by linarith only [lo,len])).trans ?_
  change pay p ≤ (best 1 n full 0 t (y + (p.finish-y)) y).unbotD (-1)
  rw [add_sub_cancel]
  cases eq : best 1 n full 0 t p.finish y with
  | bot => rw [eq] at he; exact (WithBot.bot_lt_coe _).not_ge he |>.elim
  | coe q => rw [eq] at he; exact WithBot.coe_le_coe.mp he

def moved (d : Time) (n : Counts) : AnchorField :=
  fun z w => anchorField 1 n z (moveWindow d w)

lemma of_offer (hn : good n) (hdb : d ≤ b)
    (h : moved d n ∈ offered v δ (b-d) y) :
    ∃ z : ℤ, |(z : ℝ) - y| ≤ δ * ((b : ℝ) - d) ∧
      earns n d b z y (v * ((b : ℝ) - d) - δ * ((b : ℝ) - d)) := by
  obtain ⟨z,hz,hq⟩ := h
  rw [NNReal.coe_sub hdb] at hz hq
  change _ ≤ pairValue 1 n (moveWindow d (initialWindow (b-d))) (y + (z-y)) y at hq
  simp only [add_sub_cancel,moveWindow,initialWindow,add_zero,add_tsub_cancel_of_le hdb] at hq
  obtain ⟨p,hp,hi,hj,hv⟩ := reaches hn hdb hq (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  exact ⟨z,hz,p,hp,hi,hj,(le_max_right _ _).trans hv⟩

lemma no_offer (h : AnchorLaws.{u}) (hc : Clocks P N) (d : Time) :
    P.real {ω | moved d (N ω) ∉ offered v δ t y} ≤
      P.real {ω | segmentFailure (N ω) v t t y δ} := by
  have shift : P.real {ω | moved d (N ω) ∉ offered v δ t y} =
      P.real {ω | anchorField 1 (N ω) ∉ offered v δ t y} :=
    congrArg ENNReal.toReal (((h 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hc).2.1 d).measure_mem_eq
      (offered_meas v δ t y).compl)
  rw [shift]
  apply Cell.real_event_le
  filter_upwards [(depth_and_good hc).2] with ω hn he
  exact by_contra fun bad => he (has_offer hn bad)

variable {S : Scale 1} {a : Time} {i x : ℤ}

/-- On the steering interval only accessibility matters. Reinterpret
the cell route as a square history and keep its nonnegative payment. -/
lemma link (H : Cell.PowerConnection.Span S a b)
    (hx : |(x : ℝ) - i| ≤ S.W) (hy : |(y : ℝ) - i| ≤ S.W)
    (hn : good n) (he : arms 1 a (middle S a b) i S.L n full)
    (hl : moved (middle S a b) n ∈ offered S.v S.τ (b - middle S a b) y) :
    earns n a b x y (price S a b) := by
  obtain ⟨z,hz,p,hp,h₁,h₂,hq⟩ := of_offer hn H.split.2 hl
  have zi : |(z : ℝ) - i| ≤ 2 * S.L := by
    linarith only [abs_sub_le (z : ℝ) y i, hz, H.range, hy, S.narrow]
  have xz : |(x : ℝ) - z| ≤ ((1 : unitInterval) : ℝ) * ((middle S a b : ℝ) - a) / 2 := by
    rw [abs_sub_comm]
    have hix := hx
    rw [abs_sub_comm] at hix
    linarith only [abs_sub_le (z : ℝ) y x, abs_sub_le (y : ℝ) i x, hz, hy, hix, H.start_room]
  obtain ⟨q,_,cs,hr⟩ := Cell.optimal_weight hn H.split.1 (arms_reach hn H.split.1 he zi xz)
  obtain ⟨r,hr',h₃,h₄,_,_⟩ := (moves_iff hn H.split.1).mp
    (show moves 1 n full a z (Ioc a (middle S a b)) cs x (reward 1 cs) from ⟨⟨q,hr⟩,rfl⟩)
  obtain ⟨hj,hf,hu⟩ := concatenate hp hr' (h₂.trans h₃.symm)
  refine ⟨_,hj,h₁,hf.trans h₄,?_⟩
  unfold price
  linarith only [H.last_price,hq,hu,pay_nn r]

end Connection

end TetrominoDeposition.Sh.AnchorTest
