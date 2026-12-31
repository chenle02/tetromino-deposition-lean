/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/GainsClosure.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.Pay
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Gains.RealSum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

namespace Gains

/-- Fix the moment order first. Both redraw constants and the cost of the
two sums are then independent of the space, duration and separation. -/
lemma atOrder (h : Inputs.{u}) (hp : Paired.{u}) (hv : Vacancy.{u}) (p : ℕ) :
    ∃ L : ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
        let g := fun a : ℤ => (1 + |(a:ℝ)/4|)^p * Ties.gain P N t n a
        Summable g ∧ ∑' a, g a ≤ L * scale P N t n p := by
  obtain ⟨lam,C,hl,hl',hC,hpos⟩ := hp p
  obtain ⟨J,D,c,hJ,hD,hc,hpay⟩ :=
    price (Replay.barRange h.tests.1) (half_pos hl) (by linarith)
  obtain ⟨L,hL,hsum⟩ := combine hl hl' hC hJ hc hD
  refine ⟨L,?_⟩
  intro Ω _ P _ N hN t ht n hn g
  have hS : 0 ≤ scale P N t n p :=
    Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  have hsign := (h.lower.1 Ω P N hN t ht n hn).2.2.2.1
  refine price_sum (mul_nonneg hL.le hS)
    (fun a => mul_nonneg (by positivity) (hsign a)) ?_
  let f := fun (a : ℤ) (r : ℝ) => ∫⁻ ω, ENNReal.ofReal
    (gainAt (N ω) t r.toNNReal n a) ∂P
  have eqn (a : ℤ) : ENNReal.ofReal (g a) =
      weight p a * ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), f a r := by
    dsimp only [g, weight]
    rw [ENNReal.ofReal_mul (by positivity), hv.1 Ω P N hN t ht n hn a]
  simp_rw [eqn]
  refine le_trans (lift hN t n p f J c D lam ?_)
    (hsum _ hS _ (fun u hu => (hpos Ω P N hN t ht n hn u hu).2))
  intro a r hr
  have hs : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr.1
  have hst : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
  refine (layer h.layer.1 hv hN hst hn a).trans ?_
  exact add_le_add le_rfl (mul_le_mul_right
    (tsum_le_tsum fun m => mul_le_mul_right (hpay Ω P N hN t _ hs hst n a m) _) _)

end Gains

/-- E:sh-variance-8 with one function of the order, including order zero. -/
theorem gainsFromPair : GainsFromPair.{u} := by
  intro h hp hv
  choose C hC using Gains.atOrder h hp hv
  exact ⟨C, fun Ω _ P _ N hN t ht n hn p => hC p Ω P N hN t ht n hn⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments
