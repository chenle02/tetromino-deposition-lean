/-
Le Chen. T:sh-order. The reserved row pays for a switch on the ordinary rows of a
finite box. Book, Chapter 20. Adapted from Cell.IncrementPricesPay, using the gain of the
actual enlarged square word.
-/
module

public import TetrominoDeposition.Sh.Lower.GainWait
public import TetrominoDeposition.Sh.Contacts.OnFull
public import TetrominoDeposition.Cell.IncrementPricesPay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell.Competition (boxRows boxRows_meas)
open Cell.IncrementPrices (pairRate pair_at box_indep)

universe u

private lemma pay_one {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {f : Ω → ℝ} (hi : Integrable f P)
    (hn : ∀ ω, 0 ≤ f ω) (h : ∀ᵐ ω ∂P, ω ∈ E → 1 ≤ f ω) :
    P.real E ≤ ∫ ω, f ω ∂P := by
  have hp := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hi 1
  rw [one_mul] at hp
  exact (Cell.real_event_le (r := {ω | 1 ≤ f ω}) h).trans hp

/-- The event and its time are read before exposing row q+1. On its
two-launch event the box gain is at least one, and elsewhere it is
nonnegative by the hinge estimate. -/
lemma pay_box (hd : MoveDuality) (hg : MoveGain) (hh : AnchorHinge.{u})
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) {n : ℕ} (hy : 1 ≤ n)
    {Δ r t : Time} (hΔ : Δ ≤ r) (a : ℤ) (q : ℕ) :
    pairRate 1 Δ * P.real {ω | boxRows N (fun _ => full) q ω ∈ waitSet q n a Δ r t} ≤
      ∫ ω, MoveSearch.boxGain 1 n 0 a t q (N ω) full ∂P := by
  have hm := Contacts.mark_full h
  have hy' : (1:ℤ) ≤ n := by exact_mod_cast hy
  have hq : (q:ℤ)+1 ∉ Finset.Icc (-q : ℤ) q := by simp
  have e := pair_at hm ((q:ℤ)+1) Δ (boxRows_meas hm q) (box_indep hm _ hq)
    (turnTime_meas hy' q a r t) (waitSet_meas q n a Δ r t)
    (fun _ hx => hΔ.trans (turnTime_late hy' hx.1).le)
  rw [← e]
  refine pay_one (((hh Ω P N h t 0).2.1 a n hy).1 q).1
    (((hh Ω P N h t 0).2.1 a n hy).1 q).2 ?_
  filter_upwards [(depth_and_good h).2] with ω hω hw
  exact gain_of_wait (N := N) (B := fun _ => full) (ω := ω) (q := q) (a := a)
    (Δ := Δ) (r := r) (t := t) hd hg hω.1 hy' hw.1 hw.2

end TetrominoDeposition.Sh.Lower
