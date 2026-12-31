/-
Le Chen. T:sh-order. The inverse scale of the square, first clause of V2 of
P:sh-variance. Book, Chapter 20, proof.
-/
module

public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Cell.PhysicalScaleBounds
import TetrominoDeposition.Cell.Bits
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell Cell.PhysicalScale Shells.Variables

universe u

/-- What E1 and E3 say about the common speed at slope zero. -/
structure Speed (g : ℝ → ℝ) : Prop where
  speed : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → anchorSpeed P N = g ∧
      (∀ (t : Time) (e : ℝ) (i : ℤ), Integrable (anchorScore N t e i) P) ∧
      ∀ (t : Time) (e : ℝ), anchorMean P N t e ≤ t * g e
  convex : ConvexOn ℝ univ g
  even : ∀ e, g (-e) = g e
  lip : ∀ e f, |g e - g f| ≤ |e - f|
  lower : ∀ e, 1 + |e| ≤ g e
  gain : StrictSpeedGain g

/-- Clocks exist in every universe. -/
lemma clocks_exist : ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧ ∃ N : S → Counts, Clocks P N := by
  obtain ⟨S, m, P, hP, N, B, h⟩ := bits_exist.{u} 1
  exact ⟨S, m, P, hP, N, h.1⟩

/-- A convex speed with a positive gain near zero gains at every positive slope. -/
lemma gain_of_near {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a : ℝ} (ha : 0 < a)
    (h : ∀ e : ℝ, 0 < e → e ≤ a → 0 < g e - g 0) : StrictSpeedGain g := by
  intro x hx
  rcases le_total x a with hxa | hxa
  · exact h x hx hxa
  · have := kappa_ratio_le hg ha hxa
    have h₁ : 0 < kappa g a / a := div_pos (h a ha le_rfl) ha
    exact (div_pos_iff_of_pos_right hx).mp (h₁.trans_le this)

/-- One speed for all clocks and one stationary law at slope zero. -/
theorem speed_exists (hG : AnchorGrowth.{u}) (hS : AnchorStrict.{u}) :
    ∃ g : ℝ → ℝ, Speed.{u} g ∧ ∃ ν : Measure (Profile ℝ),
      AnchorAttains.{u} 0 ν ∧ AnchorGain.{u} (g 0) ν ∧ CommonPast.{u} 0 ν := by
  obtain ⟨g, hg⟩ := hG.2.1
  obtain ⟨a, β, C, c, g', ha, -, -, -, hc, hh, hν⟩ := hS.2
  obtain ⟨S, mS, P, hP, N, hN⟩ := clocks_exist.{u}
  obtain ⟨e₁, -, -, -, hev, hcx, hlip, hlow⟩ := hg S P N hN
  obtain rfl : g' = g := (hc S P N hN).1.symm.trans e₁
  refine ⟨g', ⟨fun Ω _ Q _ M hM => ?_, hcx, hev, hlip, hlow, ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hg Ω Q M hM
    exact ⟨h₁, h₂, h₃⟩
  · refine gain_of_near hcx (a := 4 * a) (by positivity) fun e he hea => ?_
    exact (hh.2.2 e (abs_pos.mpr he.ne') (by rwa [abs_of_pos he])).1
  · obtain ⟨ν, h₁, h₂, h₃⟩ := hν 0 (by simpa using ha.le)
    exact ⟨ν, h₁, h₂, h₃⟩

/-- **The inverse scale of V2**, for the speed of E1 and E3. -/
theorem anchorInverse {g : ℝ → ℝ} (h : Speed.{u} g) : AnchorInverse g (invScale g) := by
  have hk : Continuous (kappa g) := kappa_continuous fun x y =>
    (h.lip x y).trans (le_mul_of_one_le_left (abs_nonneg _) (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith))
  have hp := fun t ht => invScale_pos h.convex hk h.gain (t := t) ht
  refine ⟨fun t ht => ⟨hp t ht, invScale_inverse h.convex hk h.gain t ht, fun a ha e => ?_⟩,
    invScale_continuousOn h.convex hk h.gain, fun s hs t ht hst => ?_,
    invScale_tendsto_atTop h.convex hk h.gain, fun s hs t ht hst => ?_⟩
  · have : invArg g t = 1 / a := by
      refine invArg_eq_of_spec h.convex h.gain (one_div_pos.mpr ha) ?_
      have e' : t * kappa g (1 / a) = a := e
      rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff ha.ne' (ne_of_gt ht)]
      linarith
    rw [invScale_eq_inv_of_pos ht, this, one_div, inv_inv]
  · rw [invScale_eq_inv_of_pos hs, invScale_eq_inv_of_pos ht]
    exact (inv_lt_inv₀ (invArg_pos h.convex hk h.gain hs) (invArg_pos h.convex hk h.gain ht)).mpr
      (invArg_strictAntiOn h.convex hk h.gain hs ht hst)
  · have hs' : (0 : ℝ) < s := hs
    have ht' : (0 : ℝ) < t := ht
    have r := invScale_sqrt_ratio h.convex hk h.gain hs' hst
    have r' := pow_le_pow_left₀ (div_pos (hp t ht') (hp s hs')).le r 2
    rw [Real.sq_sqrt (div_pos ht' hs').le, div_pow,
      div_le_div_iff₀ (pow_pos (hp s hs') 2) hs'] at r'
    change invScale g t ^ 2 / t ≤ invScale g s ^ 2 / s
    rw [div_le_div_iff₀ ht' hs']
    linarith

end TetrominoDeposition.Sh.InverseScale
