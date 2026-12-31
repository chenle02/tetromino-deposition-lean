module

public import TetrominoDeposition.Ordered.Closure
public import TetrominoDeposition.Ordered.Remainder

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

/-- Conditional weighted failure bound and cancellation for one deterministic
list, given trial frequency and successful pair measures at individual radii. -/
theorem conditionalSelection : ConditionalSelection := by
  intro Ω F _ _ P ν _ _ w J b B U K θ _ hb hK ht hk hw hd hm h
  let m := weighted P w
  let _ : IsFiniteMeasure (weighted P w) := isFiniteMeasure_withDensity_ofReal hm.2
  obtain ⟨a, ha⟩ := h.select_discount m hb ht
  have hx := conditionalExchange Ω F P ν w (B.select a) (h.select_fixed a)
    (h.select_nested a) hw hd hm
  have hs := hx.2.2.1
  refine ⟨a, ?_, ?_⟩
  · rw [weighted_real hs.compl hw hm]
    exact hx.2.2.2.2.2.2.2.2
  · let t := (1 - θ⁻¹) / 4 * J
    have hc := split_failure hs.compl h.typical (h.score_int ht a Finset.univ m)
      (h.discount_int ht a m) (fun x => (B.score_bounds ν ht a Finset.univ x).1)
      (fun x => (B.discount_pos ht a x).le) (fun x h => B.score_mul a ht h) t
    have hv := h.survival ht hK hk a Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hv
    refine hc.trans ((add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)).trans ?_)
    have he : Real.exp t * Real.exp (-((1 - θ⁻¹)/2) * J) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [t]
      ring
    rw [← mul_assoc (Real.exp t), he, neg_mul]
    dsimp [t, m]
    exact le_of_eq (by ring)

end TetrominoDeposition.Ordered
