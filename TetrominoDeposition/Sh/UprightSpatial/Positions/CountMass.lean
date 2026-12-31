/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountMass.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountOrders

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

def mass {S : Type*} [MeasurableSpace S] (P : Measure S) (M : S → Counts)
    (t r : Time) (j : ℕ) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (count (M w) t r h : ℝ≥0∞)^j ∂P

lemma mass_mono (hm : PathMaxima) (ha : AnchorReader.{u})
    (hc : Clocks μ N) (t r : Time) (j : ℕ) : Monotone (mass μ N t r j) := by
  intro x y hxy
  refine lintegral_mono_ae ?_
  filter_upwards [ha.2 Ω μ N hc] with w hw
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (count_mono hm hw.1 t r hxy)) j

/-- For fixed cut age there is a finite cap independent of the allowance
and of the physical time left. This cap may depend on r and j. -/
lemma mass_integral (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) (hc : Clocks μ N)
    (hr : r ≤ t) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    let Z := fun w => (count (N w) t r x : ℝ) ^ j
    mass μ N t r j x = ENNReal.ofReal (∫ w, Z w ∂μ) ∧
      (∫ w, Z w ∂μ) ≤ 2 * (1 + 2 * (Real.exp (4*j) * (3 * (r : ℝ))))^j := by
  intro Z
  have hi := (count_cap hw hm hs hrd ha hc t r hr x
    (show (1 : ℝ) ≤ j by exact_mod_cast hj)).2.2
  simp only [Real.rpow_natCast] at hi
  refine ⟨?_,hi.2⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ fun w => by positivity)]
  simp only [mass, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma mass_cap (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) (hc : Clocks μ N)
    (hr : r ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x, mass μ N t r j x ≤ K := by
  refine ⟨ENNReal.ofReal (2 * (1 + 2 * (Real.exp (4*j) * (3 * (r : ℝ))))^j),
    ENNReal.ofReal_ne_top, fun x => ?_⟩
  obtain ⟨e,h⟩ := mass_integral hw hm hs hrd ha hc hr hj x
  exact e.trans_le (ENNReal.ofReal_le_ofReal h)

lemma mass_short (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) {j : ℕ} (hj : 1 ≤ j)
    {A b γ : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hg : 0 < γ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (M : S → Counts), Clocks P M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
          (r:ℝ) ≤ A*h^b → mass P M t r j h ≤ ENNReal.ofReal (L * Real.exp (L*h^γ)) := by
  obtain ⟨L,hL,hh⟩ := age_cost (show (1 : ℝ) ≤ j by exact_mod_cast hj) hA hb hg
  refine ⟨L,hL,?_⟩
  intro S _ P _ M hc t r hr h hh1 he
  obtain ⟨e,hcap⟩ := mass_integral hw hm hs hrd ha hc hr hj h
  have hcost := hh h r hh1 r.2 he
  rw [Real.rpow_natCast] at hcost
  exact e.trans_le (ENNReal.ofReal_le_ofReal (hcap.trans hcost))

end TetrominoDeposition.Sh.UprightSpatial.Positions
