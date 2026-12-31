/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Pair/ShortBound.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Pair.ShortOrder
public import TetrominoDeposition.Cell.PairedContactsEndClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical

universe u

/-- At each deterministic cut, the weighted expectation has one
bound common to all t and n. Price zero and moment order zero are included. -/
lemma short_bound (ins : Inputs.{u}) (hb : CountBound.{u}) (p : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ lam < 1 ∧ 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
      ∀ h : ℝ, 1 ≤ h → ∀ s : Time, s ≤ t →
        (∑' a, weight p a * Gains.M t s n a h P N) ≤
          ENNReal.ofReal (C * scale P N t n p * Real.exp (C * h ^ (1-lam))) := by
  obtain ⟨lam,G,hl,hl',_,hg⟩ := hb
  let C := max (G (↑(p+2 : ℕ))) 1
  have hC : 1 ≤ C := le_max_right _ _
  obtain ⟨K,hK,cost⟩ := Cell.PairedEnd.cost (sub_pos.mpr hl') (le_refl (1 : ℝ)) hC p
  refine ⟨lam,K,hl,hl',hK,?_⟩
  intro Ω _ P _ N hc t _ n _ h hh s hst
  have hT : 0 ≤ scale P N t n p := zero_le_one.trans (scale_one ins hc t n p)
  let L := C * Real.exp (C * h ^ (1-lam))
  have hL : 0 ≤ L := by unfold L; positivity
  have hc' : G (↑(p+2 : ℕ)) ≤ C := le_max_left _ _
  have he : ENNReal.ofReal (G (↑(p+2 : ℕ)) *
      Real.exp (G (↑(p+2 : ℕ)) * h ^ (1-lam))) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (mul_le_mul hc'
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc' (by positivity)))
      (Real.exp_nonneg _) (zero_le_one.trans hC))
  refine (short_at ins hg hc hst n p hh).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right
    (add_le_add (add_le_add le_rfl he) (add_le_add le_rfl he)) _) _).trans ?_
  refine le_trans ?_ (cost h hh _ hT)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show
    (9*h * (1+h)^p) * (scale P N t n p * ((1+L)+(1+L))) ≤
    (3*h * (1+h)^p) * (scale P N t n p * ((1+L)+(1+L))) * (3*h^(1:ℝ)) by
      rw [Real.rpow_one]
      have hz : 0 ≤ (3*h * (1+h)^p) * (scale P N t n p * ((1+L)+(1+L))) := by positivity
      linarith only [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ 3*h by linarith) hz]))
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 9*h * (1+h)^p),
    ENNReal.ofReal_mul hT, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add zero_le_one hL, ENNReal.ofReal_one]

end TetrominoDeposition.Sh.UprightSpatial.Moments.PairBound
